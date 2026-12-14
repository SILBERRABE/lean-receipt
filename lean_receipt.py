"""Run Lean once, check pinned propositions, and report transitive axiom use."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import threading

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# Python may use a thread wait or a poll timeout in signed milliseconds.
MAX_TIMEOUT = min(int(threading.TIMEOUT_MAX), (2**31 - 1) // 1000)
# Keep generated probes to simple dotted identifiers. Lean makes the final
# decision about which letters and numeral suffixes its lexer accepts.
SEGMENT = re.compile(r"[^\W\d][\w']*")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_axioms(name: str, message: str) -> list[str]:
    if message == f"'{name}' does not depend on any axioms":
        return []
    match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]+)\]",
                         message, re.DOTALL)
    if not match:
        raise ValueError(f"unexpected axiom response for {name}: {message[:160]}")
    return sorted(s.strip() for s in match[1].split(","))


def instrument(source: str, claims: dict[str, str | None]):
    if not isinstance(claims, dict) or not claims:
        raise ValueError("provide at least one declaration")
    lines = source.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    probes = {}
    for name, claim in claims.items():
        if not isinstance(name, str) or not all(
            SEGMENT.fullmatch(part) and (part[0] == "_" or part[0].isalpha())
            for part in name.split(".")
        ):
            raise ValueError(f"expected a simple qualified Lean name, got {name!r}")
        if claim is not None:
            if not isinstance(claim, str) or not claim.strip() or "\n" in claim or "\r" in claim:
                raise ValueError(f"{name}: expected a one-line Lean proposition")
            # Infer the target without giving Lean an expected type. An
            # assignment directly to the requested claim can insert a Coe.
            actual = f"((fun {{P : Prop}} (_ : P) => P) (@{name}))"
            lines.append(f"example : @Eq Prop {actual} (show Prop from ({claim})) := rfl")
        lines.append(f"#check @{name}")
        probes[name] = len(lines)
        lines.append(f"#print axioms {name}")
    return ("\n".join(lines) + "\n").encode(), probes


def messages(output: bytes):
    # A literal U+2028 in a JSON string is legal and must stay in the record.
    for line in output.decode().split("\n"):
        if not line.strip():
            continue
        try:
            msg = json.loads(line)
            if (not isinstance(msg, dict) or not isinstance(msg.get("data"), str)
                    or msg.get("severity") not in ("information", "error", "warning")
                    or not isinstance(msg.get("pos"), dict)
                    or not isinstance(msg["pos"].get("line"), int)):
                raise ValueError
        except ValueError:
            raise ValueError(f"unrecognized Lean output: {line[:160]}") from None
        yield msg


def inspect_output(output, probes, allowed):
    info, issues, warnings, results = {}, [], [], {}
    for msg in messages(output):
        line, data = msg["pos"]["line"], msg["data"].strip()
        if msg["severity"] == "information":
            info.setdefault(line, []).append(data)
        elif msg["severity"] == "error" or "uses 'sorry'" in data:
            issues.append(f"line {line}: {data}")
        else:
            warnings.append(f"line {line}: {data}")
    for name, line in probes.items():
        if len(info.get(line, [])) != 1 or len(info.get(line + 1, [])) != 1:
            issues.append(f"{name}: missing or ambiguous Lean response")
            continue
        try:
            deps = parse_axioms(name, info[line + 1][0])
        except ValueError as exc:
            issues.append(str(exc))
            continue
        results[name] = {"type": info[line][0], "axioms": deps}
        extra = sorted(set(deps) - allowed)
        if extra:
            issues.append(f"{name}: disallowed axioms: {', '.join(extra)}")
    return results, issues, warnings


def run_lean(lean, timeout, *, program=None):
    phase = "version check" if program is None else "proof check"
    args = ["--version"] if program is None else ["--json", "--stdin"]
    try:
        return subprocess.run([lean, *args], input=program, capture_output=True,
                              timeout=timeout, check=program is None)
    except subprocess.TimeoutExpired as exc:
        raise TimeoutError(f"Lean {phase} timed out after {timeout} seconds") from exc


def check(path, claims, lean="lean", timeout=60, strict=False, *, baseline=None):
    if not 1 <= timeout <= MAX_TIMEOUT:
        raise ValueError(f"--timeout must be between 1 and {MAX_TIMEOUT} seconds")
    allowed = set() if strict else STANDARD.copy()
    if baseline is not None:
        validate_baseline(baseline)
        allowed.intersection_update(baseline["allowed_axioms"])
    original = Path(path).read_bytes()
    program, probes = instrument(original.decode("utf-8-sig"), claims)
    version = run_lean(lean, timeout).stdout.decode().strip()
    run = run_lean(lean, timeout, program=program)
    results, issues, warnings = inspect_output(run.stdout, probes, allowed)
    if run.returncode:
        issues.append(f"Lean exited with status {run.returncode}")
    if run.stderr.strip():
        issues.append(run.stderr.decode(errors="replace").strip())
    report = {"lean": version, "source_sha256": digest(original),
              "checked_input_sha256": digest(program), "allowed_axioms": sorted(allowed),
              "claims": claims, "declarations": results, "issues": issues, "warnings": warnings}
    if baseline is not None:
        issues.extend(_changes(report, baseline))
    return {"ok": not issues, **report}


def unique_claims(pairs):
    result = {}
    for key, value in pairs:
        if key in result or not isinstance(value, str):
            raise ValueError(f"duplicate name or non-string contract: {key}")
        result[key] = value
    return result


def reject_duplicates(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate field in baseline: {key}")
        result[key] = value
    return result


def validate_baseline(baseline):
    """Check that the receipt is internally consistent before using its policy."""
    if (not isinstance(baseline, dict) or baseline.get("ok") is not True
            or baseline.get("issues") != []):
        raise ValueError("baseline must be a successful receipt")
    allowed = baseline.get("allowed_axioms")
    if (not isinstance(allowed, list) or not all(isinstance(a, str) for a in allowed)
            or len(allowed) != len(set(allowed)) or not set(allowed) <= STANDARD):
        raise ValueError("invalid baseline axiom policy")
    claims = baseline.get("claims")
    previous = baseline.get("declarations")
    if (not isinstance(claims, dict) or not claims or not isinstance(previous, dict)
            or set(previous) != set(claims)):
        raise ValueError("incomplete baseline declarations")
    try:
        instrument("", claims)
    except ValueError as exc:
        raise ValueError(f"invalid baseline claims: {exc}") from exc
    for name, old in previous.items():
        if (not isinstance(old, dict) or not isinstance(old.get("type"), str)
                or not old["type"].strip()
                or not isinstance(old.get("axioms"), list)
                or not all(a in allowed for a in old["axioms"])
                or len(old["axioms"]) != len(set(old["axioms"]))):
            raise ValueError(f"invalid baseline record for {name}")


def compare(current, baseline):
    """Preserve reviewed obligations while allowing proof refactors."""
    validate_baseline(baseline)
    return _changes(current, baseline)


def _changes(current, baseline):
    changes = []
    if set(current["allowed_axioms"]) - set(baseline["allowed_axioms"]):
        changes.append("axiom policy widened")
    for name, old in baseline["declarations"].items():
        claim = baseline["claims"][name]
        if name not in current["claims"]:
            changes.append(f"{name}: removed from checks")
            continue
        if claim != current["claims"][name]:
            changes.append(f"{name}: contract changed")
        new = current["declarations"].get(name)
        if new is None:
            changes.append(f"{name}: missing checked declaration")
            continue
        if old["type"] != new["type"]:
            changes.append(f"{name}: printed type changed")
        added = sorted(set(new["axioms"]) - set(old["axioms"]))
        if added:
            changes.append(f"{name}: newly required axioms: {', '.join(added)}")
    return changes


class ReceiptParser(argparse.ArgumentParser):
    """Keep the JSON channel readable even if parsing fails before dispatch."""
    json_errors = False

    def error(self, message):
        if self.json_errors:
            print(json.dumps({"ok": False, "error": message}))
            self.exit(2)
        super().error(message)


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    parser = ReceiptParser(description=__doc__, allow_abbrev=False)
    options = argv[:argv.index("--")] if "--" in argv else argv
    parser.json_errors = "--json" in options
    parser.add_argument("file", type=Path)
    parser.add_argument("names", nargs="*", help="qualified names for an axiom-only check")
    parser.add_argument("--contracts", type=Path, help="JSON object mapping names to expected propositions")
    parser.add_argument("--baseline", type=Path, help="reject regressions from a successful JSON receipt")
    parser.add_argument("--strict", action="store_true", help="require zero axioms")
    parser.add_argument("--json", action="store_true", help="emit a machine-readable receipt")
    parser.add_argument("--lean", default="lean", help="path to the Lean executable")
    parser.add_argument("--timeout", type=int, default=60,
                        help=f"seconds per Lean invocation (1..{MAX_TIMEOUT}, default 60)")
    args = parser.parse_args(argv)
    if bool(args.contracts) == bool(args.names):
        parser.error("supply declarations or --contracts, exclusively")
    try:
        claims = (json.loads(args.contracts.read_text(encoding="utf-8-sig"),
                             object_pairs_hook=unique_claims)
                  if args.contracts else dict.fromkeys(args.names))
        previous = None
        if args.baseline:
            data = args.baseline.read_bytes()
            previous = json.loads(data.decode("utf-8-sig"), object_pairs_hook=reject_duplicates)
            if previous is None:
                raise ValueError("baseline must be a successful receipt")
        result = check(args.file, claims, args.lean, args.timeout, args.strict, baseline=previous)
        if args.baseline:
            result["baseline_sha256"] = digest(data)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        failure = {"ok": False, "error": str(exc)}
        print(json.dumps(failure) if args.json else f"ERROR {exc}", file=sys.stderr if not args.json else sys.stdout)
        return 2
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(result["lean"])
        for name, item in result["declarations"].items():
            print(item["type"])
            print("  axioms:", ", ".join(item["axioms"]) or "none")
        for item in result["warnings"]:
            print("WARN", item)
        for issue in result["issues"]:
            print("FAIL", issue)
        print("PASS" if result["ok"] else "REJECT", result["source_sha256"])
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    raise SystemExit(main())
