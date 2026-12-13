# Maintaining Lean Receipt

## Report a problem

Open an [issue](https://github.com/SILBERRABE/lean-receipt/issues/new) with a small example you can share publicly. Include the command, Lean and Python versions, expected result, actual exit status and a sanitized diagnostic. For mathematical claims, link to the statement and explain the intended interpretation. Never include credentials or private source code.

## Reproduce and review

1. Classify the report as a statement mismatch, dependency issue, compiler output change, or CLI problem. A false acceptance gets priority over a presentation problem.
2. Inspect the reproducer before executing it. Lean inputs may run arbitrary code. Reproduce in isolation and add the smallest regression test that demonstrates the issue.
3. Keep proof and contract edits easy to compare. Justify any changed hypothesis or definition. Save a receipt from the previous revision and use `--baseline` when the statement is intended to stay fixed.
4. Run `python verify.py`. Check the diff for generated files and record visible changes in [CHANGELOG.md](CHANGELOG.md).

## Release checklist

Use the pinned toolchain. Run the verification command from a clean checkout, inspect the axiom lists and review the proof against its external source. Confirm the version notes match the reviewed commit before tagging a release. If a subsequent change fixes a false acceptance, explain which earlier results should be rechecked.
