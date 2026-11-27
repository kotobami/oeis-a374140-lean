import ToeplitzPerm.Basic
import ToeplitzPerm.Obstructions

/-!
# Exact Statement of the OEIS A374140 Conjecture

This module states the original OEIS A374140 conjecture for every integer `n ≥ 1`:
for every `n ≥ 1` and every permutation `π` of `{1, …, n - 1}`, the `n × n` symmetric Toeplitz
matrix whose main diagonal is `1` and whose `d`-th off-diagonal (`1 ≤ d ≤ n - 1`) is `π(d)` has
permanent at least that of the sorted Toeplitz matrix (`π = id`).

We state both:
* `OEIS_A374140_Conjecture_Nat`: directly indexed by `n : ℕ` (`1 ≤ n`) with `ℕ`-valued matrices,
* `OEIS_A374140_Conjecture`: indexed by `m : ℕ` (`n = m + 1`) with the `ℝ`-valued `toeplitzMatrix`
  and `T0` used throughout the analytic development,
and prove their exact equivalence (`oeis_a374140_conjecture_iff_nat`).
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- The `n × n` symmetric Toeplitz matrix over `ℕ` with main diagonal `1` and `d`-th off-diagonal
equal to `(π (d - 1)).1 + 1` for `π : Equiv.Perm (Fin (n - 1))`. -/
def toeplitzMatrixNat {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j =>
    if h : i = j then 1
    else
      (π ⟨natDist i.1 j.1 - 1, by
        have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne (Fin.val_ne_of_ne h)
        have hle : natDist i.1 j.1 ≤ n - 1 := by unfold natDist; omega
        omega⟩).1 + 1

/-- The sorted `n × n` symmetric Toeplitz matrix over `ℕ` (`T_0(n)`). -/
abbrev T0Nat (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  toeplitzMatrixNat (1 : Equiv.Perm (Fin (n - 1)))

lemma toeplitzMatrixNat_symm {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (i j : Fin n) :
    toeplitzMatrixNat π i j = toeplitzMatrixNat π j i := by
  unfold toeplitzMatrixNat
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceDIte]
    congr 2
    ext
    simp [natDist_comm]

lemma toeplitzMatrixNat_diag {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (i : Fin n) :
    toeplitzMatrixNat π i i = 1 := by
  simp [toeplitzMatrixNat]

lemma T0Nat_apply {n : ℕ} (i j : Fin n) :
    T0Nat n i j = if i = j then 1 else natDist i.1 j.1 := by
  unfold T0Nat toeplitzMatrixNat
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte, ↓reduceIte, Equiv.Perm.one_apply]
    have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne (Fin.val_ne_of_ne h)
    omega

/-- The OEIS A374140 conjecture at a single matrix size `n`. -/
def OEIS_A374140_At (n : ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin (n - 1)), (T0Nat n).permanent ≤ (toeplitzMatrixNat π).permanent

/-- The original OEIS A374140 conjecture over `ℕ`, directly for all integers `n ≥ 1`. -/
def OEIS_A374140_Conjecture_Nat : Prop :=
  ∀ n : ℕ, 1 ≤ n → OEIS_A374140_At n

/-- The original OEIS A374140 conjecture over `ℝ` in terms of `T0` and `toeplitzMatrix`. -/
def OEIS_A374140_Conjecture : Prop :=
  ∀ (m : ℕ) (π : Equiv.Perm (Fin m)), (T0 m).permanent ≤ (toeplitzMatrix π).permanent

lemma toeplitzMatrix_eq_map_nat {m : ℕ} (π : Equiv.Perm (Fin m)) :
    toeplitzMatrix π = (toeplitzMatrixNat (n := m + 1) π).map (Nat.cast : ℕ → ℝ) := by
  ext i j
  rw [Matrix.map_apply]
  unfold toeplitzMatrix toeplitzMatrixNat distIdx
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte, Nat.cast_add, Nat.cast_one]

lemma permanent_toeplitzMatrix_eq_cast {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (toeplitzMatrix π).permanent = ((toeplitzMatrixNat (n := m + 1) π).permanent : ℝ) := by
  rw [toeplitzMatrix_eq_map_nat]
  unfold Matrix.permanent
  simp [Nat.cast_sum, Nat.cast_prod]

lemma permanent_T0_eq_cast (m : ℕ) :
    (T0 m).permanent = ((T0Nat (m + 1)).permanent : ℝ) :=
  permanent_toeplitzMatrix_eq_cast (1 : Equiv.Perm (Fin m))

/-- Equivalence of the `ℝ`-valued and `ℕ`-valued formulations of OEIS A374140 at size `m + 1`. -/
theorem oeis_a374140_at_succ_iff (m : ℕ) :
    (∀ π : Equiv.Perm (Fin m), (T0 m).permanent ≤ (toeplitzMatrix π).permanent) ↔
      OEIS_A374140_At (m + 1) := by
  unfold OEIS_A374140_At
  constructor
  · intro h π
    have hR := h π
    rw [permanent_T0_eq_cast, permanent_toeplitzMatrix_eq_cast] at hR
    exact_mod_cast hR
  · intro h π
    rw [permanent_T0_eq_cast, permanent_toeplitzMatrix_eq_cast]
    exact_mod_cast h π

/-- Exact equivalence between the `ℝ`-valued (`m : ℕ`) and `ℕ`-valued (`n ≥ 1`) formulations
of the full OEIS A374140 conjecture. -/
theorem oeis_a374140_conjecture_iff_nat :
    OEIS_A374140_Conjecture ↔ OEIS_A374140_Conjecture_Nat := by
  unfold OEIS_A374140_Conjecture OEIS_A374140_Conjecture_Nat
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (oeis_a374140_at_succ_iff m).mp (h m)
  · intro h m
    exact (oeis_a374140_at_succ_iff m).mpr (h (m + 1) (Nat.succ_pos m))

/-- Trivial base cases `n = 1` and `n = 2` (unique permutation in `S_0` and `S_1`). -/
theorem oeis_a374140_at_1 : OEIS_A374140_At 1 := by
  intro π
  have hπ : π = 1 := by ext x; exact Fin.elim0 x
  rw [hπ]

theorem oeis_a374140_at_2 : OEIS_A374140_At 2 := by
  intro π
  have hπ : π = 1 := by
    ext x
    have h1 := x.2
    have h2 := (π x).2
    simp only [Equiv.Perm.one_apply]
    omega
  rw [hπ]

/-- Exact verification for `n = 3` (`2! = 2` permutations) directly for `OEIS_A374140_At 3`. -/
theorem oeis_a374140_at_3 : OEIS_A374140_At 3 := by
  unfold OEIS_A374140_At
  decide

/-- Exact verification for `n = 4` (`3! = 6` permutations) directly for `OEIS_A374140_At 4`. -/
theorem oeis_a374140_at_4 : OEIS_A374140_At 4 := by
  unfold OEIS_A374140_At
  decide

end ToeplitzPerm
