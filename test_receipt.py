import itertools
import json
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from lean_receipt import (check, compare, inspect_output, instrument, messages,
                          parse_axioms, reject_duplicates, unique_claims)

HERE = Path(__file__).resolve().parent


class ParsingTests(unittest.TestCase):
    def test_unrecognized_responses(self):
        with self.assertRaises(ValueError):
            parse_axioms("demo", "'other' does not depend on any axioms")
        with self.assertRaises(ValueError):
            list(messages(b"bogus"))
        with self.assertRaises(ValueError):
            list(messages(b"{}"))

    def test_line_endings(self):
        a = instrument("-- a\r\n-- b", {"Ns.t": None})
        b = instrument("-- a\n-- b", {"Ns.t": None})
        self.assertEqual(a, b)
        self.assertEqual(a[1], {"Ns.t": 3})

    def test_missing_response(self):
        _, issues, _ = inspect_output(b"", {"test": 22}, set())
        self.assertTrue(issues)

    def test_input_validation(self):
        for claims in ({}, {"x": ""}, {"x": "True\n#check False"}, {"x\ny": None}):
            with self.assertRaises(ValueError):
                instrument("", claims)
        with self.assertRaises(ValueError):
            json.loads('{"x":"True","x":"False"}', object_pairs_hook=unique_claims)

    def test_malformed_qualified_names(self):
        for name in ("", "α..β", "₁proof", ".α", "α.", "α\u2028β", "a b", "a;#exit", 1):
            with self.subTest(name=name), self.assertRaises(ValueError):
                instrument("", {name: "True"})


class BaselineTests(unittest.TestCase):
    @staticmethod
    def sample():
        return {"ok": True, "issues": [], "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "claims": {"demo": "True"},
                "declarations": {"demo": {"type": "demo : True", "axioms": []}}}

    def test_new_standard_dependency_needs_review(self):
        current = self.sample()
        current["declarations"]["demo"]["axioms"].append("propext")
        self.assertIn("newly required axioms", compare(current, self.sample())[0])
        self.assertEqual(compare(self.sample(), current), [])

    def test_drop_or_rewrite_claim(self):
        current = self.sample()
        current["claims"]["demo"] = None
        self.assertIn("contract changed", compare(current, self.sample())[0])
        current["claims"].clear()
        self.assertIn("removed", compare(current, self.sample())[0])

    def test_type_drift(self):
        current = self.sample()
        current["declarations"]["demo"]["type"] = "demo : False → True"
        self.assertIn("type changed", compare(current, self.sample())[0])

    def test_comparison_flags_policy_downgrade(self):
        strict = dict(self.sample(), allowed_axioms=[])
        self.assertIn("axiom policy widened", compare(self.sample(), strict))
        self.assertEqual(compare(strict, self.sample()), [])

    def test_invalid_baselines(self):
        for invalid in (None, [], {"ok": True}, {"ok": False}, {"ok": 1},
                        {"ok": True, "claims": {"demo": None}, "declarations": {"demo": {}}}):
            with self.assertRaises(ValueError):
                compare(self.sample(), invalid)
        with self.assertRaises(ValueError):
            json.loads('{"ok":true,"ok":false}', object_pairs_hook=reject_duplicates)

    def test_inconsistent_success_receipts(self):
        broken = self.sample()
        broken["declarations"]["demo"]["axioms"] = ["sorryAx"]
        duplicate = self.sample()
        duplicate["declarations"]["demo"]["axioms"] = ["propext", "propext"]
        for invalid in (dict(self.sample(), issues=["Lean failed"]),
                        dict(self.sample(), allowed_axioms=["unknown"]),
                        dict(self.sample(), claims={"demo": ""}), broken, duplicate):
            with self.subTest(receipt=invalid), self.assertRaises(ValueError):
                compare(self.sample(), invalid)


class CommandTests(unittest.TestCase):
    def invoke(self, *args):
        return subprocess.run([sys.executable, "-B", str(HERE / "lean_receipt.py"), *args],
                              capture_output=True)

    def test_json_argument_errors(self):
        for args in ([], ["X.lean"], ["X.lean", "x", "--timeout", "0"],
                     ["X.lean", "x", "--timeout", "nan"], ["--unknown"]):
            with self.subTest(args=args):
                result = self.invoke(*args, "--json")
                self.assertEqual(result.returncode, 2)
                self.assertFalse(result.stderr)
                data = json.loads(result.stdout)
                self.assertIs(data["ok"], False)
                self.assertTrue(data["error"])

    def test_excessive_timeout_is_a_json_input_error(self):
        run = self.invoke(HERE / "A268965.lean", "A268965.initials", "--json",
                          "--timeout", "9" * 100)
        self.assertEqual(run.returncode, 2)
        self.assertFalse(run.stderr)
        self.assertIn("timeout", json.loads(run.stdout)["error"])

    def test_timeout_identifies_the_compiler_phase(self):
        version = subprocess.CompletedProcess(["lean"], 0, stdout=b"Lean 4")
        for phase, results in (("version", []), ("proof", [version])):
            timeout = subprocess.TimeoutExpired("lean", 2)
            with self.subTest(phase=phase), patch("lean_receipt.subprocess.run",
                                                side_effect=[*results, timeout]):
                with self.assertRaisesRegex(TimeoutError, phase + ".*2 seconds"):
                    check(HERE / "A268965.lean", {"A268965.initials": None}, timeout=2)

    def test_plain_usage_stays_on_stderr(self):
        result = self.invoke("Demo.lean")
        self.assertEqual(result.returncode, 2)
        self.assertFalse(result.stdout)
        self.assertIn(b"usage:", result.stderr)

    def test_reject_bad_baseline_before_invoking_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "baseline.json"
            path.write_text('{"ok":true,"issues":["rejected"]}', encoding="utf-8")
            failure = self.invoke(HERE / "A268965.lean", "A268965.initials", "--json",
                                  "--lean", Path(tmp) / "missing", "--baseline", path)
            self.assertEqual(failure.returncode, 2)
            self.assertIn("baseline", json.loads(failure.stdout)["error"])
            self.assertFalse(failure.stderr)
            path.write_text("null", encoding="utf-8")
            failure = self.invoke(HERE / "A268965.lean", "A268965.initials", "--json",
                                  "--baseline", path)
            self.assertEqual(failure.returncode, 2)

    def test_cli_baseline_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, old = Path(tmp) / "Proof.lean", Path(tmp) / "old.json"
            src.write_text("theorem demo : True := True.intro", encoding="utf-8")
            initial = self.invoke(src, "demo", "--json")
            self.assertEqual(initial.returncode, 0)
            old.write_bytes(initial.stdout)
            src.write_text("theorem demo : True := by trivial", encoding="utf-8")
            same = self.invoke(src, "demo", "--json", "--baseline", old)
            self.assertEqual(same.returncode, 0, same.stdout)
            self.assertIn("baseline_sha256", json.loads(same.stdout))
            src.write_text("theorem demo (_ : False) : True := trivial", encoding="utf-8")
            changed = self.invoke(src, "demo", "--json", "--baseline", old)
            self.assertEqual(changed.returncode, 1)
            self.assertIn("type changed", json.loads(changed.stdout)["issues"][0])

    def test_strict_baseline_covers_new_declarations(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, old = Path(tmp) / "Proof.lean", Path(tmp) / "strict.json"
            src.write_text("theorem demo : True := trivial\n"
                           "theorem extra (P Q : Prop) (h : P ↔ Q) : P = Q := propext h",
                           encoding="utf-8")
            seed = self.invoke(src, "demo", "--json", "--strict")
            self.assertEqual(seed.returncode, 0)
            old.write_bytes(seed.stdout)

            repeated = self.invoke(src, "demo", "--json", "--baseline", old)
            self.assertEqual(repeated.returncode, 0)
            self.assertEqual(json.loads(repeated.stdout)["allowed_axioms"], [])
            added = self.invoke(src, "demo", "extra", "--json", "--baseline", old)
            self.assertEqual(added.returncode, 1)
            self.assertIn("extra: disallowed axioms: propext", json.loads(added.stdout)["issues"])

    def test_strict_flag_can_narrow_a_standard_baseline(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, old = Path(tmp) / "Proof.lean", Path(tmp) / "normal.json"
            src.write_text("theorem demo : True := trivial", encoding="utf-8")
            old.write_bytes(self.invoke(src, "demo", "--json").stdout)
            narrowed = self.invoke(src, "demo", "--json", "--baseline", old, "--strict")
            self.assertEqual(narrowed.returncode, 0)
            self.assertEqual(json.loads(narrowed.stdout)["allowed_axioms"], [])


class IntegrationTests(unittest.TestCase):
    def proof(self, code, name="demo", claim=None, strict=False):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Demo.lean"
            path.write_text(code, encoding="utf-8")
            result = check(path, {name: claim}, strict=strict)
            self.assertEqual(path.read_text(encoding="utf-8"), code)
            return result

    def test_no_axioms(self):
        result = self.proof("theorem demo : True := True.intro", claim="True", strict=True)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["declarations"]["demo"]["axioms"], [])

    def test_unicode_qualified_contract(self):
        code = "namespace Oracle\ntheorem α₁ : True := trivial\nend Oracle"
        result = self.proof(code, "Oracle.α₁", "True", strict=True)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["declarations"]["Oracle.α₁"]["axioms"], [])

    def test_subscript_and_prime(self):
        result = self.proof("theorem proof₂' : True := trivial", "proof₂'")
        self.assertTrue(result["ok"], result)

    def test_sorry_dependency(self):
        result = self.proof("theorem hole : False := by sorry\ntheorem demo : False := hole")
        self.assertFalse(result["ok"])
        self.assertIn("sorryAx", result["declarations"]["demo"]["axioms"])

    def test_unrelated_hole(self):
        self.assertFalse(self.proof("theorem hole : False := by sorry\ntheorem demo : True := trivial")["ok"])

    def test_extra_axiom(self):
        result = self.proof("axiom magic : False\ntheorem demo : False := magic")
        self.assertFalse(result["ok"])
        self.assertIn("magic", result["declarations"]["demo"]["axioms"])

    def test_weaker_statement(self):
        result = self.proof("theorem demo (h : False) : False := h", claim="False")
        self.assertFalse(result["ok"])
        self.assertTrue(any("mismatch" in issue for issue in result["issues"]))

    def test_coercion_cannot_change_the_claim(self):
        code = """axiom unjustified : False
instance : Coe True False := ⟨fun _ => unjustified⟩
theorem demo : True := True.intro"""
        result = self.proof(code, claim="False")
        self.assertFalse(result["ok"], result)
        self.assertEqual(result["declarations"]["demo"]["axioms"], [])
        self.assertTrue(any("mismatch" in issue for issue in result["issues"]))

    def test_harmless_coercion_does_not_hide_a_different_type(self):
        code = """instance : Coe True (1 = 1) := ⟨fun _ => rfl⟩
theorem demo : True := True.intro"""
        self.assertFalse(self.proof(code, claim="1 = 1")["ok"])

    def test_definitionally_equal_statements(self):
        result = self.proof("theorem demo : 1 + 1 = 2 := rfl", claim="2 = 2")
        self.assertTrue(result["ok"], result)

    def test_unicode_line_separator_in_diagnostic(self):
        result = self.proof('#eval "x\u2028y"\ntheorem demo : True := True.intro', claim="True")
        self.assertTrue(result["ok"], result)

    def test_bad_identifier(self):
        self.assertFalse(self.proof("theorem another : True := trivial")["ok"])

    def test_oeis(self):
        result = check(HERE / "A268965.lean", json.loads((HERE / "contracts.json").read_text(encoding="utf8")))
        self.assertTrue(result["ok"], result)
        self.assertEqual(set(result["declarations"]), {
            "A268965.positiveRows", "A268965.initials",
            "A268965.recurrence", "A268965.generatingCoefficients",
            "A268965.partition", "A268965.zeroHits", "A268965.oneHit",
        })


class ModelTests(unittest.TestCase):
    def test_series_starts_at_degree_one(self):
        a = [0] + [4**(n-1) * (6*n+3) for n in range(1, 101)]
        product = [sum(a[i-j] * factor for j, factor in enumerate((1, -8, 16)) if j <= i)
                   for i in range(len(a))]
        self.assertEqual(product, [0, 9, -12] + [0] * 98)

    def test_grid_against_formula(self):
        # Independent row/column enumeration. No assumptions about transition counts.
        pairs = list(itertools.product(range(3), repeat=2))
        for n, expected in enumerate([9, 60, 336, 1728, 8448], start=1):
            accepted = 0
            for grid in itertools.product(pairs, repeat=n):
                horizontal = sum(l + r == 2 for l, r in grid)
                diagonal = sum(grid[i][1] + grid[i+1][0] == 2 for i in range(n-1))
                accepted += (horizontal + diagonal <= 1)
            self.assertEqual(accepted, expected)
            self.assertEqual(accepted, 4**(n-1) * (6*n+3))

    def test_exact_hit_partition(self):
        # A separate path enumeration includes the empty grid, which has
        # no edges and belongs to the zero-hit class.
        for n in range(6):
            counts = [0, 0]
            for path in itertools.product(range(3), repeat=2*n):
                hits = sum(a + b == 2 for a, b in zip(path, path[1:]))
                if hits <= 1:
                    counts[hits] += 1
            with self.subTest(rows=n):
                if n == 0:
                    self.assertEqual(counts, [1, 0])
                else:
                    self.assertEqual(counts[0], 3 * 2**(2*n-1))
                    self.assertEqual(counts[1], 3 * (2*n-1) * 2**(2*n-2))
                    self.assertEqual(sum(counts), 4**(n-1) * (6*n+3))


if __name__ == "__main__":
    unittest.main()
