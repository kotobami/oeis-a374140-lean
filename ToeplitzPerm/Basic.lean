import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Basic Definitions and Combinatorial Identities for OEIS A374140

For `m : ℕ` (matrix dimension `n = m + 1`) and `π : Equiv.Perm (Fin m)`, we define:
* `toeplitzMatrix π : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`,
* `prefixExcess π k` (`F(k)`),
* `quadDisp π` (`Δ(π)`),
* `rowSum π i` (`r_i(π)`).

All theorems are proved with zero `sorry` and zero non-standard axioms.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- Absolute difference of two natural numbers. -/
def natDist (a b : ℕ) : ℕ := a - b + (b - a)

lemma natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; omega

lemma natDist_self (a : ℕ) : natDist a a = 0 := by
  unfold natDist; omega

lemma natDist_pos_of_ne {a b : ℕ} (h : a ≠ b) : 0 < natDist a b := by
  unfold natDist; omega

/-- Reversal equivalence on `Fin n`. -/
def revEquiv (n : ℕ) : Fin n ≃ Fin n :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- Distance index in `Fin m` for two distinct elements `i ≠ j` of `Fin (m + 1)`. -/
def distIdx {m : ℕ} {i j : Fin (m + 1)} (h : i ≠ j) : Fin m :=
  ⟨natDist i.1 j.1 - 1, by
    have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne (Fin.val_ne_of_ne h)
    have hle : natDist i.1 j.1 ≤ m := by unfold natDist; omega
    omega⟩

lemma distIdx_symm {m : ℕ} {i j : Fin (m + 1)} (h : i ≠ j) :
    distIdx h = distIdx h.symm := by
  ext
  simp [distIdx, natDist_comm]

/-- The `(m + 1) × (m + 1)` symmetric Toeplitz matrix `T(π)` for `π : Equiv.Perm (Fin m)`. -/
def toeplitzMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if h : i = j then 1 else ((π (distIdx h)).1 + 1 : ℝ)

/-- The sorted Toeplitz matrix `T_0 = T(id)` whose permanent is OEIS A374140(m + 1). -/
abbrev T0 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  toeplitzMatrix (1 : Equiv.Perm (Fin m))

lemma toeplitzMatrix_symm {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    toeplitzMatrix π i j = toeplitzMatrix π j i := by
  unfold toeplitzMatrix
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceDIte, distIdx_symm h]

lemma toeplitzMatrix_pos {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    0 < toeplitzMatrix π i j := by
  unfold toeplitzMatrix
  split_ifs <;> positivity

lemma toeplitzMatrix_ge_one {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    1 ≤ toeplitzMatrix π i j := by
  unfold toeplitzMatrix
  split_ifs with h
  · exact le_rfl
  · have : (0 : ℝ) ≤ ((π (distIdx h)).1 : ℝ) := Nat.cast_nonneg _
    linarith

lemma toeplitzMatrix_le_m {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    toeplitzMatrix π i j ≤ (m : ℝ) := by
  unfold toeplitzMatrix
  split_ifs with h
  · exact_mod_cast hm
  · have hlt : (π (distIdx h)).1 < m := (π (distIdx h)).2
    have hle : (π (distIdx h)).1 + 1 ≤ m := hlt
    exact_mod_cast hle

lemma T0_apply {m : ℕ} (i j : Fin (m + 1)) :
    T0 m i j = if i = j then 1 else (natDist i.1 j.1 : ℝ) := by
  unfold T0 toeplitzMatrix
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte, ↓reduceIte, Equiv.Perm.one_apply, distIdx]
    have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne (Fin.val_ne_of_ne h)
    have : natDist i.1 j.1 - 1 + 1 = natDist i.1 j.1 := Nat.sub_add_cancel hpos
    exact_mod_cast this

lemma T0_ge_dist {m : ℕ} (i j : Fin (m + 1)) :
    (natDist i.1 j.1 : ℝ) ≤ T0 m i j := by
  rw [T0_apply]
  split_ifs with h
  · subst h; simp [natDist_self]
  · exact le_rfl

/-- Prefix excess `F(k) = ∑_{d < k} (π(d) - d)` in `ℤ`. -/
def prefixExcess {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) : ℤ :=
  ∑ d : Fin m, if d.1 < k then ((π d).1 : ℤ) - (d.1 : ℤ) else 0

/-- Quadratic displacement `Δ(π) = ∑_{d < m} (m - d) * (π(d) - d)` in `ℤ`. -/
def quadDisp {m : ℕ} (π : Equiv.Perm (Fin m)) : ℤ :=
  ∑ d : Fin m, ((m - d.1 : ℕ) : ℤ) * (((π d).1 : ℤ) - (d.1 : ℤ))

/-- Helper: sum of `k` distinct natural numbers is at least `∑_{i < k} i`. -/
lemma sum_range_le_sum_finset (s : Finset ℕ) :
    ∑ i ∈ Finset.range s.card, i ≤ ∑ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero =>
    simp [Finset.card_eq_zero.mp hn]
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set M := s.max' hne
    have hM_mem : M ∈ s := Finset.max'_mem s hne
    set s' := s.erase M
    have hcard : s'.card = k := by
      rw [Finset.card_erase_of_mem hM_mem, hn]; omega
    have hih := ih s' hcard
    have hM_ge : k ≤ M := by
      by_contra hlt
      push Not at hlt
      have hsub : s ⊆ Finset.range (M + 1) := by
        intro x hx
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_max' s x hx)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range, hn] at hle
      omega
    have herase : M + ∑ x ∈ s', x = ∑ x ∈ s, x :=
      Finset.add_sum_erase s (fun x => x) hM_mem
    rw [Finset.sum_range_succ, ← herase]
    omega

/-- Every prefix excess `F(k)` is nonnegative. -/
theorem prefixExcess_nonneg {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) :
    0 ≤ prefixExcess π k := by
  unfold prefixExcess
  set s : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => d.1 < k)
  have h1 : ∑ d : Fin m, (if d.1 < k then ((π d).1 : ℤ) - (d.1 : ℤ) else 0) =
      (∑ d ∈ s, ((π d).1 : ℤ)) - (∑ d ∈ s, (d.1 : ℤ)) := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib]
  rw [h1, sub_nonneg]
  set img : Finset ℕ := s.image (fun d => (π d).1)
  have hinj : Set.InjOn (fun d : Fin m => (π d).1) s := fun a _ b _ hab =>
    π.injective (Fin.ext hab)
  have hcard_img : img.card = s.card := Finset.card_image_of_injOn hinj
  have hsum_img : ∑ d ∈ s, (π d).1 = ∑ x ∈ img, x :=
    (Finset.sum_image (f := fun x : ℕ => x) hinj).symm
  have hcard_s : s.card = min k m := by
    have : s.image Fin.val = Finset.range (min k m) := by
      ext x
      simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨d, hdk, rfl⟩; exact ⟨hdk, d.2⟩
      · rintro ⟨hxk, hxm⟩; exact ⟨⟨x, hxm⟩, hxk, rfl⟩
    have hinj_val : Set.InjOn (Fin.val : Fin m → ℕ) s := fun _ _ _ _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj_val, this, Finset.card_range]
  have hsum_s : ∑ d ∈ s, d.1 = ∑ i ∈ Finset.range (min k m), i := by
    have hinj_val : Set.InjOn (Fin.val : Fin m → ℕ) s := fun _ _ _ _ h => Fin.ext h
    rw [← Finset.sum_image (f := fun x : ℕ => x) hinj_val]
    congr 1
    ext x
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨d, hdk, rfl⟩; exact ⟨hdk, d.2⟩
    · rintro ⟨hxk, hxm⟩; exact ⟨⟨x, hxm⟩, hxk, rfl⟩
  have hnat : ∑ d ∈ s, d.1 ≤ ∑ d ∈ s, (π d).1 := by
    rw [hsum_s, hsum_img, ← hcard_s, ← hcard_img]
    exact sum_range_le_sum_finset img
  exact_mod_cast hnat

@[simp]
theorem prefixExcess_zero {m : ℕ} (π : Equiv.Perm (Fin m)) : prefixExcess π 0 = 0 := by
  simp [prefixExcess]

theorem prefixExcess_eq_zero_of_ge {m : ℕ} (π : Equiv.Perm (Fin m)) {k : ℕ} (hk : m ≤ k) :
    prefixExcess π k = 0 := by
  unfold prefixExcess
  have hlt : ∀ d : Fin m, d.1 < k := fun d => lt_of_lt_of_le d.2 hk
  simp only [hlt, ↓reduceIte, Finset.sum_sub_distrib]
  have hperm : ∑ d : Fin m, ((π d).1 : ℤ) = ∑ d : Fin m, (d.1 : ℤ) :=
    Equiv.sum_comp π (fun d : Fin m => (d.1 : ℤ))
  rw [hperm, sub_self]

/-- Identity `Δ(π) = ∑_{k=0}^{m-1} F(k + 1)`. -/
theorem quadDisp_eq_sum_prefixExcess {m : ℕ} (π : Equiv.Perm (Fin m)) :
    quadDisp π = ∑ k ∈ Finset.range m, prefixExcess π (k + 1) := by
  unfold quadDisp prefixExcess
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun k => d.1 < k + 1) = Finset.Ico d.1 m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Exact quadratic identity `2 * Δ(π) = ∑_{d : Fin m} ((π d : ℤ) - d)^2`. -/
theorem two_mul_quadDisp_eq_sum_sq {m : ℕ} (π : Equiv.Perm (Fin m)) :
    2 * quadDisp π = ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 := by
  have hsum1 : ∑ d : Fin m, ((π d).1 : ℤ) = ∑ d : Fin m, (d.1 : ℤ) :=
    Equiv.sum_comp π (fun d : Fin m => (d.1 : ℤ))
  have hsum2 : ∑ d : Fin m, ((π d).1 : ℤ) ^ 2 = ∑ d : Fin m, (d.1 : ℤ) ^ 2 :=
    Equiv.sum_comp π (fun d : Fin m => (d.1 : ℤ) ^ 2)
  have hlin : ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum1, sub_self]
  have hquad : quadDisp π = (∑ d : Fin m, (d.1 : ℤ) ^ 2) - ∑ d : Fin m, (d.1 : ℤ) * ((π d).1 : ℤ) := by
    unfold quadDisp
    have h1 : ∀ d : Fin m, ((m - d.1 : ℕ) : ℤ) * (((π d).1 : ℤ) - (d.1 : ℤ)) =
        (m : ℤ) * (((π d).1 : ℤ) - (d.1 : ℤ)) + ((d.1 : ℤ) ^ 2 - (d.1 : ℤ) * ((π d).1 : ℤ)) := by
      intro d
      have hle : d.1 ≤ m := le_of_lt d.2
      rw [Nat.cast_sub hle]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, mul_zero, zero_add,
      Finset.sum_sub_distrib]
  have hsq : ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 =
      (∑ d : Fin m, ((π d).1 : ℤ) ^ 2) + (∑ d : Fin m, (d.1 : ℤ) ^ 2) -
        2 * ∑ d : Fin m, (d.1 : ℤ) * ((π d).1 : ℤ) := by
    have h2 : ∀ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 =
        ((π d).1 : ℤ) ^ 2 + (d.1 : ℤ) ^ 2 - 2 * ((d.1 : ℤ) * ((π d).1 : ℤ)) := fun d => by ring
    simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hquad, hsq, hsum2]
  ring

theorem quadDisp_nonneg {m : ℕ} (π : Equiv.Perm (Fin m)) : 0 ≤ quadDisp π := by
  have h := two_mul_quadDisp_eq_sum_sq π
  have hsq : 0 ≤ ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem quadDisp_eq_zero_iff {m : ℕ} (π : Equiv.Perm (Fin m)) :
    quadDisp π = 0 ↔ π = 1 := by
  constructor
  · intro h
    have hsq : ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 = 0 := by
      rw [← two_mul_quadDisp_eq_sum_sq, h, mul_zero]
    have hzero : ∀ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 = 0 := by
      intro d
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq d (Finset.mem_univ d)
    ext d
    have hd : ((π d).1 : ℤ) - (d.1 : ℤ) = 0 := sq_eq_zero_iff.mp (hzero d)
    have : (π d).1 = d.1 := by omega
    exact this
  · rintro rfl
    simp [quadDisp]

/-- Row sum `r_i(π) = ∑_j T(π)_{i, j}`. -/
def rowSum {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (m + 1), toeplitzMatrix π i j

/-- Row sum formula in terms of `π`. -/
lemma rowSum_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    rowSum π i = 1 +
      (∑ d : Fin m, if d.1 < i.1 then ((π d).1 + 1 : ℝ) else 0) +
      (∑ d : Fin m, if d.1 < m - i.1 then ((π d).1 + 1 : ℝ) else 0) := by
  classical
  unfold rowSum
  have hpart : (Finset.univ : Finset (Fin (m + 1))) =
      {i} ∪ (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1)) ∪
        (Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy j.1 i.1 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inr h
  have hd1 : Disjoint ({i} : Finset (Fin (m + 1))) (Finset.univ.filter (fun j => j.1 < i.1)) := by
    rw [Finset.disjoint_singleton_left]; simp
  have hd2 : Disjoint ({i} ∪ Finset.univ.filter (fun j => j.1 < i.1))
      (Finset.univ.filter (fun j => i.1 < j.1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj1 hj2
    rcases hj1 with rfl | hlt <;> omega
  conv_lhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hdiag : toeplitzMatrix π i i = 1 := by simp [toeplitzMatrix]
  rw [hdiag]
  congr 1
  · congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => ⟨i.1 - j.1 - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hv : i.1 - j₁.1 - 1 = i.1 - j₂.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨⟨i.1 - (d.1 + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold toeplitzMatrix
      have hne : i ≠ j := fun h => by subst h; omega
      have hdist : ∀ (h : i ≠ j), distIdx h = ⟨i.1 - j.1 - 1, by omega⟩ := fun _ => by
        ext; simp only [distIdx, natDist]; omega
      simp only [hne, ↓reduceDIte, hdist]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => ⟨j.1 - i.1 - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hv : j₁.1 - i.1 - 1 = j₂.1 - i.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨⟨i.1 + (d.1 + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold toeplitzMatrix
      have hne : i ≠ j := fun h => by subst h; omega
      have hdist : ∀ (h : i ≠ j), distIdx h = ⟨j.1 - i.1 - 1, by omega⟩ := fun _ => by
        ext; simp only [distIdx, natDist]; omega
      simp only [hne, ↓reduceDIte, hdist]

/-- Exact row-sum difference: `r_i(π) - r_i(id) = F(i) + F(m - i)`. -/
theorem rowSum_sub_eq {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    rowSum π i - rowSum (1 : Equiv.Perm (Fin m)) i =
      (prefixExcess π i.1 : ℝ) + (prefixExcess π (m - i.1) : ℝ) := by
  rw [rowSum_eq π i, rowSum_eq 1 i]
  have hsub : ∀ k : ℕ,
      (∑ d : Fin m, if d.1 < k then ((π d).1 + 1 : ℝ) else 0) -
      (∑ d : Fin m, if d.1 < k then ((d.1 : ℝ) + 1) else 0) = (prefixExcess π k : ℝ) := by
    intro k
    unfold prefixExcess
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> push_cast <;> ring
  simp only [Equiv.Perm.one_apply]
  linarith [hsub i.1, hsub (m - i.1)]

/-- Every row sum of `T(π)` dominates the corresponding row sum of `T_0`. -/
theorem rowSum_ge_rowSum_id {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    rowSum (1 : Equiv.Perm (Fin m)) i ≤ rowSum π i := by
  have h := rowSum_sub_eq π i
  have h1 : (0 : ℝ) ≤ (prefixExcess π i.1 : ℝ) := by exact_mod_cast prefixExcess_nonneg π i.1
  have h2 : (0 : ℝ) ≤ (prefixExcess π (m - i.1) : ℝ) := by exact_mod_cast prefixExcess_nonneg π (m - i.1)
  linarith

/-- Total sum of row-sum excesses equals `2 * Δ(π)`. -/
theorem sum_rowSum_sub_eq {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ∑ i : Fin (m + 1), (rowSum π i - rowSum (1 : Equiv.Perm (Fin m)) i) = 2 * (quadDisp π : ℝ) := by
  simp_rw [rowSum_sub_eq, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) = (quadDisp π : ℝ) := by
    rw [quadDisp_eq_sum_prefixExcess, Int.cast_sum]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, prefixExcess_zero, Int.cast_zero, zero_add, Fin.val_succ]
    rw [Fin.sum_univ_eq_sum_range (fun k => (prefixExcess π (k + 1) : ℝ)) m]
  have h2 : ∑ i : Fin (m + 1), (prefixExcess π (m - i.1) : ℝ) =
      ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) := by
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (Equiv.sum_comp (revEquiv (m + 1))
        (fun i : Fin (m + 1) => (prefixExcess π i.1 : ℝ)))
    simp [revEquiv, Fin.val_rev]
  rw [h2, h1]; ring

/-- Closed form for `2 * ∑_{r < k} (r + 1) = k * (k + 1)`. -/
lemma two_mul_sum_range_succ (k : ℕ) :
    2 * ∑ r ∈ Finset.range k, (r + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ t iht =>
    rw [Finset.sum_range_succ, mul_add, iht]
    ring

/-- Closed form for the `i`-th row sum of `T_0`: `2 * r_i(id) = 2 + i(i+1) + (m-i)(m-i+1)`. -/
theorem two_mul_rowSum_id {m : ℕ} (i : Fin (m + 1)) :
    2 * rowSum (1 : Equiv.Perm (Fin m)) i =
      2 + (i.1 : ℝ) * ((i.1 : ℝ) + 1) + ((m - i.1 : ℕ) : ℝ) * (((m - i.1 : ℕ) : ℝ) + 1) := by
  rw [rowSum_eq 1 i]
  have htri : ∀ k : ℕ, k ≤ m →
      2 * (∑ d : Fin m, if d.1 < k then ((d.1 : ℝ) + 1) else 0) = (k : ℝ) * ((k : ℝ) + 1) := by
    intro k hk
    have hsum : ∑ d : Fin m, (if d.1 < k then (d.1 + 1 : ℕ) else 0) =
        ∑ r ∈ Finset.range k, (r + 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => d.1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact Finset.mem_range.mpr hd
      · intro _ _ _ _ h; exact Fin.ext h
      · intro r hr
        have hrk : r < k := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hrk hk⟩, by simp [hrk], rfl⟩
      · intro _ _; rfl
    have hcast : (2 : ℝ) * (∑ d : Fin m, if d.1 < k then ((d.1 : ℝ) + 1) else 0) =
        ((2 * ∑ d : Fin m, if d.1 < k then (d.1 + 1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hsum, two_mul_sum_range_succ k]
    push_cast; ring
  simp only [Equiv.Perm.one_apply]
  have h1 := htri i.1 (Nat.le_of_lt_succ i.2)
  have h2 := htri (m - i.1) (Nat.sub_le m i.1)
  linarith

/-- Lower bound `4 * r_i(id) ≥ (m + 1)^2 + 3` for every row `i`. -/
theorem four_mul_rowSum_id_ge {m : ℕ} (i : Fin (m + 1)) :
    ((m + 1 : ℕ) : ℝ) ^ 2 + 3 ≤ 4 * rowSum (1 : Equiv.Perm (Fin m)) i := by
  have h := two_mul_rowSum_id i
  have hsub : ((m - i.1 : ℕ) : ℝ) = (m : ℝ) - (i.1 : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.2)]
  have hsq : (0 : ℝ) ≤ (2 * (i.1 : ℝ) - (m : ℝ)) ^ 2 := sq_nonneg _
  rw [Nat.cast_add, Nat.cast_one]
  rw [hsub] at h
  nlinarith

/-- Strict lower bound `(m + 1)^2 / 4 < r_i(id)`. -/
theorem rowSum_id_gt_quarter_sq {m : ℕ} (i : Fin (m + 1)) :
    ((m + 1 : ℕ) : ℝ) ^ 2 / 4 < rowSum (1 : Equiv.Perm (Fin m)) i := by
  linarith [four_mul_rowSum_id_ge i]

/-- Lemma 5.1 (Isoperimetric Bound on Prefix Excesses in exact integer form):
`F(k)^3 ≤ 16 * Δ(π)^2`. -/
theorem prefixExcess_cube_le {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) :
    (prefixExcess π k) ^ 3 ≤ 16 * (quadDisp π) ^ 2 := by
  set L : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => d.1 < k ∧ k ≤ (π d).1)
  set R : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => k ≤ d.1 ∧ (π d).1 < k)
  set S : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => d.1 < k)
  set S_in : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => d.1 < k ∧ (π d).1 < k)
  have hSL : S = S_in ∪ L := by
    ext d; simp only [S, S_in, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdSL : Disjoint S_in L := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [S_in, L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hS_pre : S.map π.symm.toEmbedding = S_in ∪ R := by
    ext d
    simp only [S, S_in, R, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_union]
    constructor
    · rintro ⟨e, he, hed⟩
      have hpi : (π d).1 < k := by rw [← hed]; simpa using he
      by_cases hdk : d.1 < k
      · exact Or.inl ⟨hdk, hpi⟩
      · exact Or.inr ⟨by omega, hpi⟩
    · rintro (⟨_, hpi⟩ | ⟨_, hpi⟩)
      · exact ⟨π d, hpi, by simp⟩
      · exact ⟨π d, hpi, by simp⟩
  have hdSR : Disjoint S_in R := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [S_in, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcard_eq : L.card = R.card := by
    have h1 : S.card = S_in.card + L.card := by rw [hSL, Finset.card_union_of_disjoint hdSL]
    have h2 : S.card = S_in.card + R.card := by
      have := Finset.card_map π.symm.toEmbedding (s := S)
      rw [← this, hS_pre, Finset.card_union_of_disjoint hdSR]
    omega
  set c : ℕ := L.card
  have hF_eq : prefixExcess π k =
      (∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ))) + ∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) := by
    have hF1 : prefixExcess π k = (∑ d ∈ S, ((π d).1 : ℤ)) - ∑ d ∈ S, (d.1 : ℤ) := by
      unfold prefixExcess
      rw [← Finset.sum_filter, Finset.sum_sub_distrib]
    have hsum_img : ∑ d ∈ S, ((π d).1 : ℤ) =
        (∑ d ∈ S_in, ((π d).1 : ℤ)) + ∑ d ∈ L, ((π d).1 : ℤ) := by
      rw [hSL, Finset.sum_union hdSL]
    have hsum_dom : ∑ d ∈ S, (d.1 : ℤ) =
        (∑ d ∈ S_in, ((π d).1 : ℤ)) + ∑ d ∈ R, ((π d).1 : ℤ) := by
      have hmap : ∑ d ∈ S, (d.1 : ℤ) = ∑ d ∈ S.map π.symm.toEmbedding, ((π d).1 : ℤ) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl; intro d _; simp
      rw [hmap, hS_pre, Finset.sum_union hdSR]
    have hc_eq : (L.card : ℤ) = (R.card : ℤ) := by exact_mod_cast hcard_eq
    rw [hF1, hsum_img, hsum_dom, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc_eq]
    ring
  have hsq_L : ∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1) ^ 2 ≤
      ∑ d ∈ L, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 := by
    apply Finset.sum_le_sum; intro d hd
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have h1 : 0 ≤ ((π d).1 : ℤ) - (k : ℤ) + 1 := by omega
    have h2 : ((π d).1 : ℤ) - (k : ℤ) + 1 ≤ ((π d).1 : ℤ) - (d.1 : ℤ) := by omega
    nlinarith
  have hsq_R : ∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) ^ 2 ≤
      ∑ d ∈ R, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 := by
    apply Finset.sum_le_sum; intro d hd
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have h1 : 0 ≤ (k : ℤ) - ((π d).1 : ℤ) := by omega
    have h2 : (k : ℤ) - ((π d).1 : ℤ) ≤ (d.1 : ℤ) - ((π d).1 : ℤ) := by omega
    nlinarith
  have hdLR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsum_sq_le : (∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1) ^ 2) +
      (∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) ^ 2) ≤ 2 * quadDisp π := by
    rw [two_mul_quadDisp_eq_sum_sq]
    calc (∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1) ^ 2) +
          (∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) ^ 2)
        ≤ (∑ d ∈ L, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2) +
          (∑ d ∈ R, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2) := add_le_add hsq_L hsq_R
      _ = ∑ d ∈ L ∪ R, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 := (Finset.sum_union hdLR).symm
      _ ≤ ∑ d : Fin m, (((π d).1 : ℤ) - (d.1 : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hsum_pos_sq : ∀ (T : Finset ℕ), (∀ x ∈ T, 1 ≤ x) →
      (T.card : ℤ) ^ 3 ≤ 3 * ∑ x ∈ T, (x : ℤ) ^ 2 := by
    intro T hT
    induction hn : T.card generalizing T with
    | zero => simp [Finset.card_eq_zero.mp hn]
    | succ r ih =>
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set M := T.max' hne
      have hM_mem : M ∈ T := Finset.max'_mem T hne
      have hM_ge : r + 1 ≤ M := by
        by_contra hlt; push Not at hlt
        have hsub : T ⊆ Finset.Icc 1 M := fun x hx =>
          Finset.mem_Icc.mpr ⟨hT x hx, Finset.le_max' T x hx⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc, hn] at hle; omega
      set T' := T.erase M
      have hcard' : T'.card = r := by rw [Finset.card_erase_of_mem hM_mem, hn]; omega
      have hih := ih T' (fun x hx => hT x (Finset.mem_of_mem_erase hx)) hcard'
      rw [← Finset.add_sum_erase T (fun x => (x : ℤ) ^ 2) hM_mem]
      have hM_cast : (r : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast hM_ge
      have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      push_cast
      nlinarith
  have hcube_L : (c : ℤ) ^ 3 ≤ 3 * ∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1) ^ 2 := by
    set TL : Finset ℕ := L.image (fun d => (π d).1 - k + 1)
    have hinjL : Set.InjOn (fun d : Fin m => (π d).1 - k + 1) L := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at hab
      exact π.injective (Fin.ext (by omega))
    have hcardL : TL.card = c := Finset.card_image_of_injOn hinjL
    have h1 := hsum_pos_sq TL (by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩; omega)
    rw [hcardL, Finset.sum_image hinjL] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num))
    apply Finset.sum_congr rfl; intro d hd
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have : (((π d).1 - k + 1 : ℕ) : ℤ) = ((π d).1 : ℤ) - (k : ℤ) + 1 := by omega
    rw [this]
  have hcube_R : (c : ℤ) ^ 3 ≤ 3 * ∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) ^ 2 := by
    set TR : Finset ℕ := R.image (fun d => k - (π d).1)
    have hinjR : Set.InjOn (fun d : Fin m => k - (π d).1) R := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at hab
      exact π.injective (Fin.ext (by omega))
    have hcardR : TR.card = c := by rw [Finset.card_image_of_injOn hinjR, ← hcard_eq]
    have h1 := hsum_pos_sq TR (by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hd; omega)
    rw [hcardR, Finset.sum_image hinjR] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num))
    apply Finset.sum_congr rfl; intro d hd
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have : ((k - (π d).1 : ℕ) : ℤ) = (k : ℤ) - ((π d).1 : ℤ) := by omega
    rw [this]
  have hc_cube : (c : ℤ) ^ 3 ≤ 3 * quadDisp π := by linarith
  have hcs : ∀ (t : Finset (Fin m)) (f : Fin m → ℤ),
      (∑ x ∈ t, f x) ^ 2 ≤ (t.card : ℤ) * ∑ x ∈ t, (f x) ^ 2 := by
    intro t f
    have hnn : 0 ≤ ∑ x ∈ t, ∑ y ∈ t, (f x - f y) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ x ∈ t, ∑ y ∈ t, (f x - f y) ^ 2 =
        2 * ((t.card : ℤ) * ∑ x ∈ t, (f x) ^ 2 - (∑ x ∈ t, f x) ^ 2) := by
      have h1 : ∀ x, ∑ y ∈ t, (f x - f y) ^ 2 =
          (t.card : ℤ) * (f x) ^ 2 - 2 * (f x * ∑ y ∈ t, f y) + ∑ y ∈ t, (f y) ^ 2 := by
        intro x
        have : ∀ y, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := fun y => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  set SL : ℤ := ∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1)
  set SR : ℤ := ∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ))
  have hFL_le : prefixExcess π k ≤ SL + SR := by
    rw [hF_eq]
    have : ∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ)) ≤ SL := by
      apply Finset.sum_le_sum; intro d _; omega
    linarith
  have hCS_L : SL ^ 2 ≤ (c : ℤ) * ∑ d ∈ L, (((π d).1 : ℤ) - (k : ℤ) + 1) ^ 2 :=
    hcs L (fun d => ((π d).1 : ℤ) - (k : ℤ) + 1)
  have hCS_R : SR ^ 2 ≤ (c : ℤ) * ∑ d ∈ R, ((k : ℤ) - ((π d).1 : ℤ)) ^ 2 := by
    have := hcs R (fun d => (k : ℤ) - ((π d).1 : ℤ))
    rwa [← hcard_eq] at this
  have hF_sq : (prefixExcess π k) ^ 2 ≤ 4 * (c : ℤ) * quadDisp π := by
    have hF_nn : 0 ≤ prefixExcess π k := prefixExcess_nonneg π k
    have hsum_sq : (SL + SR) ^ 2 ≤ 2 * (SL ^ 2 + SR ^ 2) := by nlinarith [sq_nonneg (SL - SR)]
    have h1 : (prefixExcess π k) ^ 2 ≤ (SL + SR) ^ 2 := by nlinarith
    have h2 : SL ^ 2 + SR ^ 2 ≤ (c : ℤ) * (2 * quadDisp π) := by
      have hc_nn : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
      nlinarith
    nlinarith
  have hF_nn : 0 ≤ prefixExcess π k := prefixExcess_nonneg π k
  have hD_nn : 0 ≤ quadDisp π := quadDisp_nonneg π
  have h6 : ((prefixExcess π k) ^ 3) ^ 2 ≤ (16 * (quadDisp π) ^ 2) ^ 2 := by
    have ha : ((prefixExcess π k) ^ 2) ^ 3 ≤ (4 * (c : ℤ) * quadDisp π) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg _) hF_sq 3
    have hb : (4 * (c : ℤ) * quadDisp π) ^ 3 = 64 * (c : ℤ) ^ 3 * (quadDisp π) ^ 3 := by ring
    have hc : 64 * (c : ℤ) ^ 3 * (quadDisp π) ^ 3 ≤ 64 * (3 * quadDisp π) * (quadDisp π) ^ 3 := by
      have hD3 : 0 ≤ (quadDisp π) ^ 3 := pow_nonneg hD_nn 3
      nlinarith
    have hd : 64 * (3 * quadDisp π) * (quadDisp π) ^ 3 ≤ (16 * (quadDisp π) ^ 2) ^ 2 := by
      have hD4 : 0 ≤ (quadDisp π) ^ 4 := pow_nonneg hD_nn 4
      nlinarith
    have he : ((prefixExcess π k) ^ 3) ^ 2 = ((prefixExcess π k) ^ 2) ^ 3 := by ring
    linarith
  have hRHS_nn : 0 ≤ 16 * (quadDisp π) ^ 2 := by positivity
  nlinarith [pow_nonneg hF_nn 3]

end ToeplitzPerm
