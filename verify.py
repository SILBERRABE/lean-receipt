"""Run the same release checks locally and in CI, from any working directory."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(*args, capture=False, expected=0):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE if capture else None)
    if result.returncode != expected:
        if capture:
            print(result.stdout.decode(errors="replace"), file=sys.stderr)
        raise SystemExit(f"Expected status {expected}, got {result.returncode} from {args}")
    return result.stdout


def verify():
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    expected = toolchain.split(":v")[-1]
    version = run("lean", "--version", capture=True).decode().strip()
    if f"version {expected}," not in version:
        raise SystemExit(f"Please use {toolchain}. Found {version}")
    run("lean", "A268965.lean")
    run(sys.executable, "-B", "-m", "unittest", "-v")
    check = [sys.executable, "-B", "lean_receipt.py", "A268965.lean",
             "--contracts", "contracts.json", "--json"]
    receipt = json.loads(run(*check, capture=True))
    rejected = json.loads(run(*check, "--strict", capture=True, expected=1))
    if (receipt["ok"] is not True or rejected["ok"] is not False
            or not rejected["issues"]
            or not all("disallowed axioms" in i for i in rejected["issues"])):
        raise SystemExit("Unexpected result for the standard or zero-axiom policy")
    print("Verified", len(receipt["declarations"]), "declarations on", version)
    print("Source SHA-256", receipt["source_sha256"])


if __name__ == "__main__":
    verify()
