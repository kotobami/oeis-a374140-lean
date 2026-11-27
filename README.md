# OEIS A374140 Lean-verified partial result

Published by [@kotobami](https://github.com/kotobami). This repository contains an AI-assisted Lean 4 formalization of a partial result on symmetric Toeplitz permanent minimization.

## Problem and verified scope

For each size $n\ge 1$, consider the symmetric Toeplitz matrices with main diagonal equal to 1 and the numbers $1,\ldots,n-1$ assigned to the off-diagonal bands, one number per band. The conjecture says that placing the numbers in ascending order of distance from the main diagonal minimizes the permanent among all these matrices. [OEIS A374140](https://oeis.org/A374140)

| Lean theorem | Proved range |
| --- | --- |
| `oeis_a374140_small_n` in [`SmallCases.lean`](ToeplitzPerm/SmallCases.lean) | Every size $1\le n\le 8$ |
| `oeis_a374140_large_n` in [`AsymptoticTheoremC.lean`](ToeplitzPerm/AsymptoticTheoremC.lean) | Every size $n\ge 2^{66}$ and every assignment of the bands |

The conjecture for all sizes is stated as `OEIS_A374140_Conjecture_Nat` in [`Conjecture.lean`](ToeplitzPerm/Conjecture.lean). A proof covering every size in $9\le n<2^{66}$ remains open in this development. The supporting results include a quantitative capacity bound and a permanent comparison for permutations sufficiently far from the sorted order.

The C programs in [`scripts/`](scripts/) reproduced zero violations through $n=13$. They evaluate surviving candidates using integer arithmetic and prune candidates using floating-point bounds. This computation is separate from the Lean proofs above.

## Reproduce the Lean checks

The repository pins Lean and Mathlib to `v4.36.0`. With `elan` available, run the following commands in the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

The source was independently rebuilt on macOS arm64. The axiom audit for 32 declarations, including both scope theorems, reported only `propext`, `Classical.choice`, and `Quot.sound`.

## 日本語

OEIS A374140 の部分解です。1×1〜8×8と、サイズが $2^{66}$ 以上のすべての行列について、指定された帯を小さい順に並べた場合にパーマネントが最小となることをLean 4で検証しました。全サイズを対象とする予想には未証明の範囲が残っています。公開者は [@kotobami](https://github.com/kotobami) です。
