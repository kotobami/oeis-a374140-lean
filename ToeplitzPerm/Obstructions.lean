import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.NormNum

/-!
# Small Cases and Algebraic Obstructions for OEIS A374140

We provide machine-checked proofs (over `ℤ`, using `decide`) of:
1. Exact values of OEIS A374140 for `n = 2, 3, 4`: `2, 11, 117`.
2. Exhaustive proof of the OEIS A374140 conjecture for `n = 3, 4`.
3. Counterexamples disproving the general-weight adjacent-swap lemma at `n = 4`:
   * `(1; 5, 2, 1)` gives `1481 < 1518` for `(1; 5, 1, 2)`.
   * Strictly distinct `(1; 100, 3, 2)` gives `104376104 < 106284834` for `(1; 100, 2, 3)`.
4. Counterexample showing necessity of `x₀ ≤ a₁` even for global minimality (`n = 5`).
-/

open Matrix

namespace ToeplitzPerm.Obstructions

/-- General `2 × 2` symmetric Toeplitz matrix over `ℤ`. -/
def symToep2 (x0 x1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = j then x0 else x1

/-- General `3 × 3` symmetric Toeplitz matrix over `ℤ`. -/
def symToep3 (x0 x1 x2 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j =>
    match (i.1 - j.1) + (j.1 - i.1) with
    | 0 => x0
    | 1 => x1
    | _ => x2

/-- General `4 × 4` symmetric Toeplitz matrix over `ℤ`. -/
def symToep4 (x0 x1 x2 x3 : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    match (i.1 - j.1) + (j.1 - i.1) with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | _ => x3

/-- General `5 × 5` symmetric Toeplitz matrix over `ℤ`. -/
def symToep5 (x0 x1 x2 x3 x4 : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j =>
    match (i.1 - j.1) + (j.1 - i.1) with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | _ => x4

/-- Exact values of OEIS A374140 for `n = 2, 3, 4`. -/
theorem a374140_n2 : (symToep2 1 1).permanent = 2 := by decide
theorem a374140_n3 : (symToep3 1 1 2).permanent = 11 := by decide
theorem a374140_n4 : (symToep4 1 1 2 3).permanent = 117 := by decide

/-- Exhaustive verification of OEIS A374140 for `n = 3` (all `2! = 2` permutations). -/
theorem a374140_min_n3 :
    (symToep3 1 1 2).permanent < (symToep3 1 2 1).permanent := by decide

/-- Exhaustive verification of OEIS A374140 for `n = 4` (all `3! = 6` permutations). -/
theorem a374140_min_n4 :
    (symToep4 1 1 2 3).permanent < (symToep4 1 1 3 2).permanent ∧
    (symToep4 1 1 2 3).permanent < (symToep4 1 2 1 3).permanent ∧
    (symToep4 1 1 2 3).permanent < (symToep4 1 2 3 1).permanent ∧
    (symToep4 1 1 2 3).permanent < (symToep4 1 3 1 2).permanent ∧
    (symToep4 1 1 2 3).permanent < (symToep4 1 3 2 1).permanent := by decide

/-- Disproof of the general-weight adjacent-swap lemma at `n = 4`:
fixing the adjacent inversion `(x2, x3) = (2, 1) → (1, 2)` *strictly increases* the permanent
from `1481` to `1518`. -/
theorem adjacent_swap_counterexample_n4 :
    (symToep4 1 5 2 1).permanent = 1481 ∧
    (symToep4 1 5 1 2).permanent = 1518 ∧
    (symToep4 1 5 2 1).permanent < (symToep4 1 5 1 2).permanent := by decide

/-- Strictly distinct positive counterexample to the general-weight adjacent-swap lemma at `n = 4`:
`(1; 100, 3, 2)` gives `104376104 < 106284834` for `(1; 100, 2, 3)`. -/
theorem adjacent_swap_counterexample_distinct_n4 :
    (symToep4 1 100 3 2).permanent = 104376104 ∧
    (symToep4 1 100 2 3).permanent = 106284834 ∧
    (symToep4 1 100 3 2).permanent < (symToep4 1 100 2 3).permanent := by decide

set_option maxRecDepth 4000 in
/-- Counterexample showing `x₀ ≤ a₁` is essential even for global minimality (`n = 5`):
with `x₀ = 10 > 0 = a₁`, the sorted ordering `(10; 0, 2, 1000, 1000)` has strictly *larger*
permanent than `(10; 2, 0, 1000, 1000)`. -/
theorem diag_bound_necessary_n5 :
    (symToep5 10 2 0 1000 1000).permanent < (symToep5 10 0 2 1000 1000).permanent := by decide

end ToeplitzPerm.Obstructions
