# Change log

## Unreleased

- Run the full verification command on pushes to `main`, pull requests
  targeting `main` and manual workflow dispatches using a read-only token.
- Prove the zero-hit and one-hit formulas separately and check their sum.
  The example gains three contracts while retaining its four earlier ones.
- Return exit code 2 for out-of-range timeouts, including valid JSON in
  machine-readable mode. Timeout messages identify which compiler phase expired.
- Keep the baseline's axiom restrictions for new declarations too. Recheck
  any additions made against a strict receipt without repeating `--strict`.
- Reject inconsistent success receipts before invoking Lean. Older checks
  could accept a baseline with recorded failures or axioms outside its own
  policy. Regenerate any edited or incomplete baseline from reviewed source.

## 0.1.0 · 2026-12-14

The first public version checks Lean proofs against reviewed propositions. It includes an independent proof of the closed form and recurrence for [OEIS A268965](https://oeis.org/A268965). The initial tests cover coercions, added premises, hidden axioms and invalid output.

### Changes since the [initial commit](https://github.com/SILBERRABE/lean-receipt/commit/cc760f51cf1658caf7271fe1f0fb99f153c8129b)

| Change | Reproduction or check |
| --- | --- |
| Argument errors with `--json` now return parseable output. | `python lean_receipt.py Demo.lean --timeout 0 --json` exits with code 2 and one error object. |
| Qualified names accept Greek letters, subscript digits and primes. | Regression tests cover `Oracle.α₁` and `proof₂'`. |
| `--baseline` detects lost checks, type changes, contract edits and additional axioms. | The command tests accept a different proof of the same type and reject a new premise. |
| The grid example now proves the full coefficient identity with explicit zero padding. | `A268965.generatingCoefficients` covers every degree. An independent test checks degrees 0 through 100. |
| `python verify.py` runs the release checks in a single command. | Checks version, standalone compilation, the complete suite and both axiom policies. |

The scope of the proof and its connection to the OEIS entry are described in [PROOF.md](PROOF.md).
