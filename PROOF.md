# Counting two-column grids with at most one hit

R. H. Hardin defined [OEIS A268965](https://oeis.org/A268965). The [entry, revision 8](https://oeis.org/A268965/internal) lists a closed form and a generating function conjectured by Colin Barker in January 2019. This is an independent Lean derivation of the closed form and the coefficient recurrence. The label in the entry does not establish priority.

## Model

Each of the $n$ rows has two digits from $\{0,1,2\}$. Count a hit when the endpoints of a horizontal or antidiagonal edge sum to two. Allow at most one hit in the **whole** grid. Each edge is counted once.

```text
L₁ ─ R₁
   ╱
L₂ ─ R₂
   ╱
L₃ ─ R₃
```

`Grid n` has precisely three choices for each cell. `sumGrids` sums the indicator over both cells of the first row, then over the rest of the grid. Each constructor records a unique ordered pair and tail. `hits` checks the horizontal edge in that row and the edge from the previous right digit. There is no incoming edge at the top.

## Short derivation

Read left to right, top to bottom. The allowed edges are exactly the $2n-1$ consecutive pairs. Given digit $d$, the unique next digit making a hit is $2-d$. The other two choices avoid a hit.

* Zero hits give $3\cdot 2^{2n-1}$ possibilities.
* One hit gives $3(2n-1)2^{2n-2}$ possibilities, by choosing its location.

Adding yields $a(n)=4^{n-1}(6n+3)$ for $n\ge 1$.

## What Lean checks

[The proof](A268965.lean) uses induction on rows so it can work directly on grids. With a predecessor, four of nine next rows add zero hits, four add one and one adds two. The theorem `continuations` proves simultaneously that after one previous hit the remaining $n$ rows have $4^n$ choices, and after zero previous hits they have $(n+1)4^n$ choices. `step` derives the transition from the finite sum. For the first row, six choices avoid a hit and three make one.

| Declaration | Statement |
| --- | --- |
| `positiveRows` | The conjectured formula for every positive height |
| `partition` | Every accepted grid has either zero hits or exactly one, including at height zero. |
| `zeroHits` | At height $m+1$, exactly $6\cdot4^m$ grids have no hits. |
| `oneHit` | At height $m+1$, exactly $(6m+3)4^m$ grids have one hit. |
| `initials` | $a(1)=9$ and $a(2)=60$ |
| `recurrence` | $a(k+3)+16a(k+1)=8a(k+2)$ for $k\ge 0$ |
| `generatingCoefficients` | Every coefficient of $(1-4x)^2 A(x)$ agrees with $9x-12x^2$ |

For $A(x)=\sum_{n\ge1}a(n)x^n$, multiplication by $x$ shifts the coefficient sequence and inserts a zero at the front. The new theorem uses integer coefficients and two shifts to verify the product with $1-8x+16x^2$. The empty grid has count one, but the series starts in degree one. A separate zero constant term prevents an off-by-one error. Lean checks the coefficient identity for all degrees. Interpreting it as division by $(1-4x)^2$ is the usual formal power series argument.

## Independent check

For two rows, 24 grids have no hits and 36 have one. To reproduce this split
in Lean, append the following checks after the namespace closes.

```lean
example : A268965.exactHits 2 0 = 24 := by rw [A268965.zeroHits 1]
example : A268965.exactHits 2 1 = 36 := by rw [A268965.oneHit 1]
```

The two cases are disjoint by their indicators. The finite sum distributes over their pointwise sum by `sumGrids_add`. The zero-hit proof spends the hit budget before reading the grid. The one-hit proof uses the partition and the closed form, without assuming the path formula.

`python -B -m unittest -v` enumerates all 66,429 grids for heights 1 through 5 using explicit coordinate pairs, obtaining 9, 60, 336, 1728 and 8448. A separate path enumeration checks both classes for heights 0 through 5. The Lean formulas cover all positive heights.

## 中文推导

每行从左到右读，上一行右格与下一行左格相连。所有要检查的边恰好构成一条长为 $2n-1$ 的路径。首格有三种选法。之后若前一格为 $d$，填 $2-d$ 恰好命中一次，其余两个选项都不会命中。分别计数零次和恰好一次命中的情形，相加即得通项。Lean 直接在两列网格上逐行归纳，同时验证初值和递推式。这里不主张首次发现，也未修改 OEIS 条目。
