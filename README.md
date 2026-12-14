# Lean Receipt

**How many ternary grids have at most one adjacent pair summing to two?** For $n$ rows and two columns, counting horizontal and antidiagonal edges, the answer is $4^{n-1}(6n+3)$ for every $n ≥ 1$. This repository proves the formula in Lean 4 and provides a reusable checker for reviewing proof changes.

**[Read the worked proof of OEIS A268965](PROOF.md)** · [Lean source](A268965.lean) · [Pinned propositions](contracts.json) · [中文说明](#中文说明)

A proof patch can compile after someone adds a premise to the theorem. A text search for `sorry` also misses a dependency on an invented axiom. Lean Receipt asks Lean to type-check the named declaration against a separate proposition and inspect its dependencies.

## Run the example

Use Python 3.10+ and [Lean 4 via elan](https://lean-lang.org/install/). The included `lean-toolchain` selects Lean 4.8.0. There are no Python packages or Mathlib downloads.

Run `python verify.py` for a full release check. It also verifies that the strict zero-axiom policy rejects this example for the expected reason. [GitHub Actions](https://github.com/SILBERRABE/lean-receipt/actions/workflows/verify.yml) runs the same check on changes to `main` and pull requests targeting it. To run individual checks, use the commands below.

```sh
lean A268965.lean
python lean_receipt.py A268965.lean --contracts contracts.json
python lean_receipt.py A268965.lean --contracts contracts.json --json > receipt.json
python -B -m unittest -v
```

Seven pinned declarations cover the first two counts, a closed form for every positive height, a second-order recurrence, every coefficient of the generating function identity and the partition into zero-hit and one-hit grids. For two rows the total of 60 splits into 24 and 36. The proof uses only `Classical.choice`, `Quot.sound` and `propext` as axioms.

## Use it on your code

Save this as `Demo.lean`.

```lean
theorem keep (P : Prop) (h : P) : P := h
```

Save the intended proposition separately as `expected.json` and keep it under review.

```json
{"keep": "∀ P : Prop, P → P"}
```

```sh
python lean_receipt.py Demo.lean --contracts expected.json --strict
python lean_receipt.py Demo.lean keep --json
```

The first command requires the stated type and zero axioms. Try changing the theorem to `theorem keep (P : Prop) (h : P) (_ : False) : P := h`. Lean accepts that declaration on its own. The contract check fails because of the new premise. The second command checks only the dependencies and reports the actual type.

| Option | Behavior |
| --- | --- |
| `--contracts FILE` | Each fully qualified name maps to one line of Lean code expressing a proposition. |
| `--strict` | Reject even the three allowed standard axioms. |
| `--baseline FILE` | Compare the current checks against an earlier successful JSON receipt. |
| `--json` | Include SHA-256 of the source bytes and of the generated checker input. |
| `--lean PATH` | Select an installed Lean executable. |
| `--timeout N` | Give the version query and proof check N seconds each, default 60. Run `--help` for the supported range. |

Exit status **0** means the policy passed. **1** means rejection, including compilation failure, missing responses, a reported `sorry` warning anywhere in the file, or an unexpected axiom in a checked declaration. **2** means input, tool, timeout or protocol error. With `--json`, even argument errors produce one object on stdout with `ok: false` and an `error` message.

## Review a proof update

Keep a reviewed receipt outside the change under test. This catches a missing theorem even when the patch also deletes its entry from the contract file. A baseline must have an empty `issues` list, a valid axiom policy and matching declarations with dependencies permitted by that policy. Inconsistent receipts stop the check before Lean runs.

```sh
python lean_receipt.py A268965.lean --contracts contracts.json --json > reviewed.json
# After editing the proof
python lean_receipt.py A268965.lean --contracts contracts.json --baseline reviewed.json
```

Each previous check must remain present with the same contract text and printed type. Adding an axiom fails even if it is on the standard allowlist. New declarations and smaller dependency sets are welcome.

The baseline's axiom policy applies to **all** checks, including newly added names. A receipt created with `--strict` keeps later checks at zero axioms even if you omit that flag. Adding `--strict` can narrow a standard policy. The report's `allowed_axioms` lists the effective policy.

Use the same Lean version and pretty-print options on both sides. Renamed binders and formatting changes can trigger a review. The baseline records what was checked previously and must itself come from a trusted source.

## What the receipt covers

The tool infers the type of each named proof independently. It asks Lean to establish definitional equality with the contract by reflexivity. This prevents a coercion from silently converting a proof to a different statement. Equivalent expressions such as `1+1` and `2` can still agree.

The checker appends an `example` for each contract, then `#check` and `#print axioms` in memory. It feeds the result to `lean --json --stdin` and matches diagnostics by line. It never edits the source. Use simple qualified names such as `Oracle.α₁` or `proof₂'`. Quoted identifiers are unsupported. Close all namespaces before the check. Imported modules must already be available to Lean. In Lake projects run `lake env python lean_receipt.py …` from the project root.

Review definitions, imports and the contract together. The same proposition text can change meaning if a definition changes. The digest covers one source file, not its transitive imports or compiler. The report is unsigned and relies on honest compiler output. Lean source and contracts can execute code. Only use trusted inputs, or run them in isolation. This version is tested with Lean 4.8.0 and rejects unrecognized output.

## 中文说明

用独立的 JSON 文件固定待证命题。工具调用 Lean 检查声明能否直接证明该命题，并列出传递依赖的公理。适合复核人工或编程助手生成的证明。示例从三值网格的定义推导 OEIS A268965 的通项和递推式。运行上面的四条命令即可复现。审查时还需要核对定义本身是否符合题意。

## Contributing

See the [review and release checklist](CONTRIBUTING.md) and [change log](CHANGELOG.md). Licensed under [MIT](LICENSE).
