# OEIS A374140 Lean-verified partial result

This repository contains an AI-assisted Lean 4 formalization of a partial result on symmetric Toeplitz permanent minimization. A preprint draft describing it is in [`paper/`](paper/).

## Problem and verified scope

For each size $n\ge 1$, consider the symmetric Toeplitz matrices with main diagonal equal to 1 and the numbers $1,\ldots,n-1$ assigned to the off-diagonal bands, one number per band. The conjecture says that placing the numbers in ascending order of distance from the main diagonal minimizes the permanent among all these matrices. [OEIS A374140](https://oeis.org/A374140)

| Lean theorem | Statement |
| --- | --- |
| `oeis_a374140_small_n_le_11` in [`SmallCasesUpTo11.lean`](ToeplitzPerm/SmallCasesUpTo11.lean) | Every size $1\le n\le 11$ |
| `oeis_a374140_large_n` in [`AsymptoticTheoremC.lean`](ToeplitzPerm/AsymptoticTheoremC.lean) | Every size $n\ge 2^{66}$ |
| `oeis_a374140_proven_range_11` in [`SmallCasesUpTo11.lean`](ToeplitzPerm/SmallCasesUpTo11.lean) | Both ranges together |
| `oeis_a374140_conjecture_of_polarization` in [`PolarizationReduction.lean`](ToeplitzPerm/PolarizationReduction.lean) | The conjecture for all sizes follows from the two-point rearrangement conjecture `PolarizationConjecture` |
| `oeis_a374140_conjecture_of_q1` in [`Q1Reduction.lean`](ToeplitzPerm/Q1Reduction.lean) | The conjecture for all sizes follows from the zigzag $q=1$ conjecture `Q1PolarizationConjecture` |

The conjecture for all sizes is stated as `OEIS_A374140_Conjecture_Nat` in [`Conjecture.lean`](ToeplitzPerm/Conjecture.lean). The range $12\le n<2^{66}$ remains open in this development, and so do `PolarizationConjecture` and `Q1PolarizationConjecture`. Both reductions also hold size by size (`oeis_a374140_at_of_polarization`, `oeis_a374140_at_of_q1`).

Comments in the Lean files cite theorem and lemma numbers of the paper in [`paper/`](paper/). The declaration names `lemma_6_3` and `lemma_6_4` follow an earlier numbering; they are Lemma 6.4 and Lemma 7.1 of the paper.

For $n=9,10,11$, a proved capacity bound excludes the permutations far from the sorted order. The permanents of the remaining 3,047, 17,563 and 109,437 permutations are evaluated exactly inside the Lean kernel with `decide +kernel`, without `native_decide`. These checks are in the files `Ball9Part*`, `Ball10Data`, `Ball10Part*` and `Ball11Part*`, and the scripts in [`scripts/gen/`](scripts/gen/) regenerate them.

The C programs in [`scripts/`](scripts/) reproduced zero violations through $n=13$. They evaluate surviving candidates using integer arithmetic and prune candidates using floating-point bounds. This computation is separate from the Lean proofs above.

## Reproduce the Lean checks

The repository pins Lean and Mathlib to `v4.36.0`. With `elan` available, run the following commands in the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

The axiom audit covers 53 declarations, including every theorem in the table above, and reports only `propext`, `Classical.choice`, and `Quot.sound`. The development uses no `sorry` and no `native_decide`.

The kernel checks for $n=10$ and $n=11$ need a lot of memory. On a 16 GB machine, build `ToeplitzPerm.Ball10Data` alone first (up to about 10 GB). Then build the `Ball10Part*` and `Ball11Part*` modules three at a time (3–4 GB each), and run `lake build` last. The 24 `Ball11Part*` files took about 12 CPU hours, or about 4 hours with three running in parallel.

The earlier version covering $n\le 8$ was independently rebuilt in a separate macOS arm64 environment. The current version covering $n\le 11$ has so far been built and audited on one macOS arm64 machine.

## License

The Lean code and the scripts in this repository are released under the Apache License 2.0 (see [`LICENSE`](LICENSE)). The paper in [`paper/`](paper/) is not covered by this license.

## 日本語

OEIS A374140 の部分解です。1×1〜11×11と、サイズが $2^{66}$ 以上のすべての行列について、指定された帯を小さい順に並べた場合にパーマネントが最小となることをLean 4で検証しました。残る範囲（12 以上 $2^{66}$ 未満）については、全サイズの予想が一つの補題（`Q1PolarizationConjecture`）から従うことまでをLeanで証明しています。その補題自体は未証明です。論文の原稿は [`paper/`](paper/) にあります。Lean のコードとスクリプトは Apache License 2.0 で公開しています（`paper/` の論文は対象外です）。
