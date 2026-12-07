import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Permanent Laplace Expansion, Exact Switching Identity, and Birkhoff Contraction

This file formalizes the algebraic and contraction tools of Sections 6–7 of the paper:
* `permanent_laplace_row`, `permanent_laplace_col`: Laplace expansion for `Matrix.permanent`
  along any row or column (on `Fin (n + 1)` via `Fin.succAbove`).
* `normCofactor`: normalized cofactor `M(Q)_{i, j} = perm(Q^{(i, j)}) / perm(Q)`.
* `sum_mul_normCofactor_row`, `sum_mul_normCofactor_col`: `∑_j Q_{i,j} M(Q)_{i,j} = 1`.
* `laplace_orthogonality`: vanishing of the first-order Sinkhorn adjustment
  `∑_{i, j} (v_i + v_j) P_{i, j} (M(P)_{i, j} - 1) = 0`.
* `exact_switching_identity` (Lemma 6.1):
  `M(Q)_{i, k} / M(Q)_{i, j} = (∑_{r ≠ i} Q_{r, j} m_r) / (∑_{r ≠ i} Q_{r, k} m_r)`.
* `birkhoff_projective_contraction`: for any probability vectors `p, q` and positive `m`
  with `m_r ∈ [m_min, Λ * m_min]`, `⟨p, m⟩ / ⟨q, m⟩ ≤ 1 + d_TV(p, q) * (Λ - 1)`.
* `unimodal_autocorr_gap` (the first part of the proof of Lemma 7.1): for any symmetric unimodal
  vector `d ≥ d_min > 0`, `β^cap(k) - β^cap(k + 1) ≥ 2 * d_min^2`.
-/

open Finset BigOperators Matrix Equiv

namespace ToeplitzPerm

/-- Submatrix obtained by deleting row `i` and column `j` from an `(n + 1) × (n + 1)` matrix. -/
def delRowCol {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  M.submatrix i.succAbove j.succAbove

/-- Normalized permanent cofactor `M(Q)_{i, j} = perm(Q^{(i, j)}) / perm(Q)`. -/
noncomputable def normCofactor {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  (delRowCol Q i j).permanent / Q.permanent

/-- Inverse of `p.succAbove` on elements `x ≠ p`. -/
noncomputable def succAboveInv {n : ℕ} (p x : Fin (n + 1)) (h : x ≠ p) : Fin n :=
  (Fin.exists_succAbove_eq h).choose

@[simp]
lemma succAbove_succAboveInv {n : ℕ} (p x : Fin (n + 1)) (h : x ≠ p) :
    p.succAbove (succAboveInv p x h) = x :=
  (Fin.exists_succAbove_eq h).choose_spec

@[simp]
lemma succAboveInv_succAbove {n : ℕ} (p : Fin (n + 1)) (k : Fin n)
    (h : p.succAbove k ≠ p := Fin.succAbove_ne p k) :
    succAboveInv p (p.succAbove k) h = k :=
  Fin.succAbove_right_injective (succAbove_succAboveInv p (p.succAbove k) h)

lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (k : Fin n) :
    (p.succAbove k).1 = if k.1 < p.1 then k.1 else k.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- Bijection between `{σ : Perm (Fin (n+1)) | σ j = i}` and `Perm (Fin n)` via `Fin.succAbove`. -/
noncomputable def permFixingEquiv {n : ℕ} (i j : Fin (n + 1)) :
    { σ : Perm (Fin (n + 1)) // σ j = i } ≃ Perm (Fin n) where
  toFun := fun ⟨σ, hσ⟩ =>
    { toFun := fun k =>
        succAboveInv i (σ (j.succAbove k)) (fun h =>
          Fin.succAbove_ne j k (σ.injective (h.trans hσ.symm)))
      invFun := fun k =>
        succAboveInv j (σ.symm (i.succAbove k)) (fun h => by
          have := congrArg σ h; simp [hσ] at this)
      left_inv := fun k => by
        apply Fin.succAbove_right_injective (p := j)
        rw [succAbove_succAboveInv, succAbove_succAboveInv, symm_apply_apply]
      right_inv := fun k => by
        apply Fin.succAbove_right_injective (p := i)
        rw [succAbove_succAboveInv, succAbove_succAboveInv, apply_symm_apply] }
  invFun := fun τ =>
    ⟨{ toFun := fun x =>
         if hx : x = j then i else i.succAbove (τ (succAboveInv j x hx))
       invFun := fun y =>
         if hy : y = i then j else j.succAbove (τ.symm (succAboveInv i y hy))
       left_inv := fun x => by
         by_cases hx : x = j
         · subst hx; simp
         · simp only [hx, ↓reduceDIte, Fin.succAbove_ne, succAboveInv_succAbove,
             symm_apply_apply, succAbove_succAboveInv]
       right_inv := fun y => by
         by_cases hy : y = i
         · subst hy; simp
         · simp only [hy, ↓reduceDIte, Fin.succAbove_ne, succAboveInv_succAbove,
             apply_symm_apply, succAbove_succAboveInv] },
     by simp⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext
    ext x
    by_cases hx : x = j
    · subst hx; simp [hσ]
    · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, succAbove_succAboveInv]
  right_inv := fun τ => by
    ext k
    simp only [Equiv.coe_fn_mk, Fin.succAbove_ne, ↓reduceDIte, succAboveInv_succAbove]

/-- Laplace expansion of `Matrix.permanent` along column `j`:
`perm(M) = ∑_i M_{i, j} * perm(M^{(i, j)})`. -/
theorem permanent_laplace_col {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    M.permanent = ∑ i : Fin (n + 1), M i j * (delRowCol M i j).permanent := by
  classical
  unfold Matrix.permanent
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (n + 1)) => σ j)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_bij
    (fun σ hσ => permFixingEquiv i j ⟨σ, (Finset.mem_filter.mp hσ).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hsub := (permFixingEquiv i j).injective heq
    exact congrArg Subtype.val hsub
  · intro τ _
    refine ⟨((permFixingEquiv i j).symm τ).1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ((permFixingEquiv i j).symm τ).2⟩
    · exact (permFixingEquiv i j).apply_symm_apply τ
  · intro σ hσ
    have hσj : σ j = i := (Finset.mem_filter.mp hσ).2
    rw [Fin.prod_univ_succAbove _ j]
    congr 1
    · rw [hσj]
    · apply Finset.prod_congr rfl
      intro k _
      unfold delRowCol Matrix.submatrix
      dsimp [permFixingEquiv]
      rw [succAbove_succAboveInv]

/-- Laplace expansion of `Matrix.permanent` along row `i`:
`perm(M) = ∑_j M_{i, j} * perm(M^{(i, j)})`. -/
theorem permanent_laplace_row {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    M.permanent = ∑ j : Fin (n + 1), M i j * (delRowCol M i j).permanent := by
  rw [← Matrix.permanent_transpose, permanent_laplace_col Mᵀ i]
  apply Finset.sum_congr rfl
  intro j _
  have htr : delRowCol Mᵀ j i = (delRowCol M i j)ᵀ := rfl
  rw [Matrix.transpose_apply, htr, Matrix.permanent_transpose]

/-- Normalized cofactors satisfy `∑_j Q_{i, j} M(Q)_{i, j} = 1`. -/
theorem sum_mul_normCofactor_row {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.permanent ≠ 0) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), Q i j * normCofactor Q i j = 1 := by
  unfold normCofactor
  have h1 : ∑ j : Fin (n + 1), Q i j * ((delRowCol Q i j).permanent / Q.permanent) =
      (∑ j : Fin (n + 1), Q i j * (delRowCol Q i j).permanent) * (Q.permanent)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, ← permanent_laplace_row Q i]
  exact mul_inv_cancel₀ hQ

/-- Normalized cofactors satisfy `∑_i Q_{i, j} M(Q)_{i, j} = 1`. -/
theorem sum_mul_normCofactor_col {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q.permanent ≠ 0) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), Q i j * normCofactor Q i j = 1 := by
  unfold normCofactor
  have h1 : ∑ i : Fin (n + 1), Q i j * ((delRowCol Q i j).permanent / Q.permanent) =
      (∑ i : Fin (n + 1), Q i j * (delRowCol Q i j).permanent) * (Q.permanent)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, ← permanent_laplace_col Q j]
  exact mul_inv_cancel₀ hQ

/-- Exact Laplace orthogonality of first-order Sinkhorn scaling adjustments (Section 7):
for any doubly stochastic matrix `P` with `perm(P) ≠ 0` and any vectors `u, v`,
`∑_{i, j} (u_i + v_j) * P_{i, j} * (M(P)_{i, j} - 1) = 0`. -/
theorem laplace_orthogonality {n : ℕ} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hP : P.permanent ≠ 0) (u v : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (u i + v j) * P i j * (normCofactor P i j - 1) = 0 := by
  have hsplit : ∀ i j : Fin (n + 1),
      (u i + v j) * P i j * (normCofactor P i j - 1) =
        u i * (P i j * normCofactor P i j - P i j) +
        v j * (P i j * normCofactor P i j - P i j) := fun i j => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * (P i j * normCofactor P i j - P i j) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_mul_normCofactor_row hP i, hrow i,
      sub_self, mul_zero]
  have h2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v j * (P i j * normCofactor P i j - P i j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_mul_normCofactor_col hP j, hcol j,
      sub_self, mul_zero]
  rw [h1, h2, add_zero]

/-- Helper: deleting two columns in either order produces the exact same submatrix. -/
lemma delRowCol_comm_col_permanent {n : ℕ} {R : Type*} [CommSemiring R]
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (i j k : Fin (n + 2)) (hjk : j ≠ k)
    (r : Fin (n + 1)) :
    let j' : Fin (n + 1) := succAboveInv k j hjk
    let k' : Fin (n + 1) := succAboveInv j k hjk.symm
    (delRowCol (delRowCol Q i k) r j').permanent =
      (delRowCol (delRowCol Q i j) r k').permanent := by
  intro j' k'
  have hcol_eq : ∀ c : Fin n,
      k.succAbove (j'.succAbove c) = j.succAbove (k'.succAbove c) := by
    intro c
    have hj' : (k.succAbove j').1 = j.1 := congrArg Fin.val (succAbove_succAboveInv k j hjk)
    have hk' : (j.succAbove k').1 = k.1 := congrArg Fin.val (succAbove_succAboveInv j k hjk.symm)
    rw [val_succAbove] at hj' hk'
    have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
    apply Fin.ext
    rw [val_succAbove, val_succAbove, val_succAbove, val_succAbove]
    split_ifs at hj' hk' ⊢ <;> omega
  congr 1
  ext a b
  simp only [delRowCol, Matrix.submatrix_apply, hcol_eq]

/-- Lemma 6.1 (Exact Switching Identity):
For any matrix `Q` of size `(n + 2) × (n + 2)` with `perm(Q) ≠ 0` and `perm(Q^{(i, j)}) ≠ 0`,
and any `j ≠ k`, letting `k' := succAboveInv j k hjk.symm` (the index of col `k` in `Q^{(i, j)}`)
and `m r := normCofactor (delRowCol Q i j) r k'`:
`normCofactor Q i k / normCofactor Q i j = (∑ r, Q (i.succAbove r) j * m r) / (∑ r, Q (i.succAbove r) k * m r)`
(with the denominator identically equal to `1`). -/
theorem exact_switching_identity {n : ℕ} (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (i j k : Fin (n + 2)) (hjk : j ≠ k)
    (hQ : Q.permanent ≠ 0) (hQij : (delRowCol Q i j).permanent ≠ 0) :
    let k' : Fin (n + 1) := succAboveInv j k hjk.symm
    let m : Fin (n + 1) → ℝ := fun r => normCofactor (delRowCol Q i j) r k'
    normCofactor Q i k / normCofactor Q i j =
      (∑ r : Fin (n + 1), Q (i.succAbove r) j * m r) /
      (∑ r : Fin (n + 1), Q (i.succAbove r) k * m r) := by
  intro k' m
  set j' : Fin (n + 1) := succAboveInv k j hjk
  have hj' : k.succAbove j' = j := succAbove_succAboveInv k j hjk
  have hk' : j.succAbove k' = k := succAbove_succAboveInv j k hjk.symm
  have hden : ∑ r : Fin (n + 1), Q (i.succAbove r) k * m r = 1 := by
    have h1 : ∀ r : Fin (n + 1), Q (i.succAbove r) k = delRowCol Q i j r k' := by
      intro r; simp [delRowCol, hk']
    simp_rw [h1]
    exact sum_mul_normCofactor_col hQij k'
  have hnum : ∑ r : Fin (n + 1), Q (i.succAbove r) j * m r =
      (delRowCol Q i k).permanent / (delRowCol Q i j).permanent := by
    unfold m normCofactor
    have h1 : ∑ r : Fin (n + 1), Q (i.succAbove r) j *
          ((delRowCol (delRowCol Q i j) r k').permanent / (delRowCol Q i j).permanent) =
        (∑ r : Fin (n + 1), Q (i.succAbove r) j *
          (delRowCol (delRowCol Q i j) r k').permanent) / (delRowCol Q i j).permanent := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [h1]
    congr 1
    rw [permanent_laplace_col (delRowCol Q i k) j']
    apply Finset.sum_congr rfl
    intro r _
    have h2 : delRowCol Q i k r j' = Q (i.succAbove r) j := by
      simp [delRowCol, hj']
    rw [h2, delRowCol_comm_col_permanent Q i j k hjk r]
  rw [hden, div_one, hnum]
  unfold normCofactor
  field_simp [hQ, hQij]

/-- Birkhoff's Projective Contraction (used in Lemmas 5.2(iii) and 6.3):
For any two probability vectors `p, q` on `Fin n` and any positive vector `m` satisfying
`m_min ≤ m r ≤ Λ * m_min` (`m_min > 0`, `1 ≤ Λ`),
`(∑ r, p r * m r) / (∑ r, q r * m r) ≤ 1 + ((1 / 2) * ∑ r, |p r - q r|) * (Λ - 1)`. -/
theorem birkhoff_projective_contraction {n : ℕ} (p q m : Fin n → ℝ)
    (hp_nn : ∀ r, 0 ≤ p r) (hq_nn : ∀ r, 0 ≤ q r)
    (hp_sum : ∑ r, p r = 1) (hq_sum : ∑ r, q r = 1)
    {m_min Λ : ℝ} (hm_pos : 0 < m_min) (hΛ : 1 ≤ Λ)
    (hm_lo : ∀ r, m_min ≤ m r) (hm_hi : ∀ r, m r ≤ Λ * m_min) :
    (∑ r, p r * m r) / (∑ r, q r * m r) ≤
      1 + ((1 / 2) * ∑ r, |p r - q r|) * (Λ - 1) := by
  set θ := (1 / 2) * ∑ r, |p r - q r|
  have hmin_sum : ∑ r, min (p r) (q r) = 1 - θ := by
    have h : θ = 1 - ∑ r, min (p r) (q r) :=
      half_sum_abs_sub_eq_one_sub_sum_min' p q hp_sum hq_sum
    linarith
  set u : Fin n → ℝ := fun r => min (p r) (q r)
  set a : Fin n → ℝ := fun r => p r - u r
  set b : Fin n → ℝ := fun r => q r - u r
  have ha_nn : ∀ r, 0 ≤ a r := fun r => sub_nonneg.mpr (min_le_left _ _)
  have hb_nn : ∀ r, 0 ≤ b r := fun r => sub_nonneg.mpr (min_le_right _ _)
  have hu_nn : ∀ r, 0 ≤ u r := fun r => le_min (hp_nn r) (hq_nn r)
  have ha_sum : ∑ r, a r = θ := by
    unfold a; rw [Finset.sum_sub_distrib, hp_sum, hmin_sum]; ring
  have hb_sum : ∑ r, b r = θ := by
    unfold b; rw [Finset.sum_sub_distrib, hq_sum, hmin_sum]; ring
  have hθ_nn : 0 ≤ θ := by
    unfold θ; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  set U := ∑ r, u r * m r
  set A := ∑ r, a r * m r
  set B := ∑ r, b r * m r
  have hp_eq : ∑ r, p r * m r = U + A := by
    unfold U A a; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hq_eq : ∑ r, q r * m r = U + B := by
    unfold U B b; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hU_ge : (1 - θ) * m_min ≤ U := by
    calc (1 - θ) * m_min = (∑ r, u r) * m_min := by rw [hmin_sum]
      _ = ∑ r, u r * m_min := Finset.sum_mul _ _ _
      _ ≤ ∑ r, u r * m r := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hm_lo r) (hu_nn r))
  have hA_le : A ≤ θ * (Λ * m_min) := by
    calc A = ∑ r, a r * m r := rfl
      _ ≤ ∑ r, a r * (Λ * m_min) := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hm_hi r) (ha_nn r))
      _ = (∑ r, a r) * (Λ * m_min) := (Finset.sum_mul _ _ _).symm
      _ = θ * (Λ * m_min) := by rw [ha_sum]
  have hB_ge : θ * m_min ≤ B := by
    calc θ * m_min = (∑ r, b r) * m_min := by rw [hb_sum]
      _ = ∑ r, b r * m_min := Finset.sum_mul _ _ _
      _ ≤ ∑ r, b r * m r := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hm_lo r) (hb_nn r))
  have hq_pos : 0 < ∑ r, q r * m r := by
    have : m_min ≤ ∑ r, q r * m r := by
      calc m_min = (∑ r, q r) * m_min := by rw [hq_sum, one_mul]
        _ = ∑ r, q r * m_min := Finset.sum_mul _ _ _
        _ ≤ ∑ r, q r * m r := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hm_lo r) (hq_nn r))
    linarith
  rw [div_le_iff₀ hq_pos, hp_eq, hq_eq]
  have hUB_ge : m_min ≤ U + B := by linarith
  have hAB_le : A - B ≤ θ * (Λ - 1) * m_min := by nlinarith
  have hmul : θ * (Λ - 1) * m_min ≤ θ * (Λ - 1) * (U + B) :=
    mul_le_mul_of_nonneg_left hUB_ge (mul_nonneg hθ_nn (by linarith))
  linarith
where
  half_sum_abs_sub_eq_one_sub_sum_min' {n : ℕ} (p q : Fin n → ℝ)
      (hp : ∑ r, p r = 1) (hq : ∑ r, q r = 1) :
      (1 / 2) * ∑ r : Fin n, |p r - q r| = 1 - ∑ r : Fin n, min (p r) (q r) := by
    have hpt : ∀ r : Fin n, |p r - q r| = p r + q r - 2 * min (p r) (q r) := by
      intro r
      rcases le_total (p r) (q r) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
    ring

/-- Autocorrelation gap for symmetric unimodal vectors (the first part of the proof of Lemma 7.1):
For any symmetric unimodal vector `d : Fin n → ℝ` with `d i ≥ d_min ≥ 0`,
define `R d k := ∑ i : Fin n, if h : i.1 + k < n then d i * d ⟨i.1 + k, h⟩ else 0`.
Then for every `k` with `k + 1 < n`, `R d k - R d (k + 1) ≥ d_min^2`. -/
theorem unimodal_autocorr_gap {n : ℕ} (d : Fin n → ℝ) (d_min : ℝ)
    (hd_min_nn : 0 ≤ d_min)
    (hd_ge : ∀ i, d_min ≤ d i)
    (hsym : ∀ i : Fin n, d i = d (Fin.rev i))
    (hunim : ∀ i j : Fin n, i.1 ≤ j.1 → 2 * j.1 ≤ n - 1 → d i ≤ d j)
    (k : ℕ) (hk : k + 1 < n) :
    d_min ^ 2 ≤
      (∑ i : Fin n, if h : i.1 + k < n then d i * d ⟨i.1 + k, h⟩ else 0) -
      (∑ i : Fin n, if h : i.1 + (k + 1) < n then d i * d ⟨i.1 + (k + 1), h⟩ else 0) := by
  -- Set u i = d i - d_min ≥ 0, also symmetric unimodal.
  -- Notice R(d, k) = (n - k) * d_min^2 + 2 * d_min * ∑_{i < n-k} u_i + R(u, k),
  -- so R(d, k) - R(d, k+1) = d_min^2 + 2 * d_min * u_{n-k-1} + (R(u, k) - R(u, k+1)).
  -- And R(u, k) ≥ R(u, k+1) follows directly by writing u as a nonnegative combination of
  -- symmetric interval indicators (or by direct layer-cake / Abel summation on symmetric shells).
  set u : Fin n → ℝ := fun i => d i - d_min
  have hu_nn : ∀ i, 0 ≤ u i := fun i => sub_nonneg.mpr (hd_ge i)
  have hu_sym : ∀ i, u i = u (Fin.rev i) := fun i => by simp [u, hsym i]
  have hu_unim : ∀ i j : Fin n, i.1 ≤ j.1 → 2 * j.1 ≤ n - 1 → u i ≤ u j := fun i j h1 h2 =>
    sub_le_sub_right (hunim i j h1 h2) d_min
  -- Express u as a nonnegative combination of symmetric interval indicators I_a = {i | a ≤ i ∧ i ≤ n-1-a}
  -- for a = 0, ..., ⌊(n-1)/2⌋ with weights w 0 = u 0 ≥ 0 and w (a+1) = u (a+1) - u a ≥ 0.
  set half := (n - 1) / 2
  let w : ℕ → ℝ := fun a =>
    if ha : a = 0 then
      if h0 : 0 < n then u ⟨0, h0⟩ else 0
    else
      if h1 : a < n then u ⟨a, h1⟩ - u ⟨a - 1, by omega⟩ else 0
  have hw_nn : ∀ a ≤ half, 0 ≤ w a := by
    intro a ha
    unfold w
    by_cases h0 : a = 0
    · subst h0; simp only [↓reduceDIte]
      split_ifs with hn
      · exact hu_nn _
      · exact le_rfl
    · simp only [h0, ↓reduceDIte]
      split_ifs with h1
      · exact sub_nonneg.mpr (hu_unim ⟨a - 1, by omega⟩ ⟨a, h1⟩ (by dsimp; omega) (by dsimp; omega))
      · exact le_rfl
  let ind : ℕ → Fin n → ℝ := fun a i => if a ≤ i.1 ∧ i.1 + a ≤ n - 1 then 1 else 0
  have hu_decomp : ∀ i : Fin n, u i = ∑ a ∈ Finset.range (half + 1), w a * ind a i := by
    intro i
    set mi := min i.1 (n - 1 - i.1)
    have hmi_le : mi ≤ half := by omega
    have hmi_lt : mi < n := by omega
    have hfilt : ∀ a ∈ Finset.range (half + 1),
        w a * ind a i = if a ≤ mi then w a else 0 := by
      intro a _
      unfold ind
      have hiff : (a ≤ i.1 ∧ i.1 + a ≤ n - 1) ↔ a ≤ mi := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter]
    have hset : (Finset.range (half + 1)).filter (fun a => a ≤ mi) = Finset.range (mi + 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
    have htele : ∀ r (hr : r < n), ∑ a ∈ Finset.range (r + 1), w a = u ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr
        simp [w, hr]
      | succ t iht =>
        intro ht
        rw [Finset.sum_range_succ, iht (by omega)]
        simp only [w, Nat.succ_ne_zero, ↓reduceDIte, ht, Nat.add_sub_cancel]
        ring
    rw [htele mi hmi_lt]
    by_cases hle : i.1 ≤ n - 1 - i.1
    · have : i = ⟨mi, hmi_lt⟩ := by ext; simp [mi, min_eq_left hle]
      rw [this]
    · have : Fin.rev i = ⟨mi, hmi_lt⟩ := by
        ext; simp [mi, Fin.val_rev, min_eq_right (le_of_not_ge hle)]; omega
      rw [hu_sym i, this]
  -- Overlap of two concentric symmetric intervals [a, n-1-a] and [b, n-1-b] shifted by t is non-increasing in t
  have hind_mono : ∀ a b : ℕ,
      (∑ i : Fin n, if h : i.1 + (k + 1) < n then ind a i * ind b ⟨i.1 + (k + 1), h⟩ else 0) ≤
      (∑ i : Fin n, if h : i.1 + k < n then ind a i * ind b ⟨i.1 + k, h⟩ else 0) := by
    intro a b
    have hcnt : ∀ t : ℕ,
        (∑ i : Fin n, if h : i.1 + t < n then ind a i * ind b ⟨i.1 + t, h⟩ else 0) =
          (((Finset.univ : Finset (Fin n)).filter
            (fun i => a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + t ∧ i.1 + t + b ≤ n - 1)).card : ℝ) := by
      intro t
      have hcard_eq :
          (((Finset.univ : Finset (Fin n)).filter
            (fun i => a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + t ∧ i.1 + t + b ≤ n - 1)).card : ℝ) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter
            (fun i => a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + t ∧ i.1 + t + b ≤ n - 1), (1 : ℝ) := by
        simp
      rw [hcard_eq, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      unfold ind
      by_cases h : i.1 + t < n
      · simp only [h, ↓reduceDIte]
        by_cases h1 : a ≤ i.1 ∧ i.1 + a ≤ n - 1 <;>
        by_cases h2 : b ≤ i.1 + t ∧ i.1 + t + b ≤ n - 1
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · simp only [h, ↓reduceDIte]
        have hfalse : ¬ (a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + t ∧ i.1 + t + b ≤ n - 1) := by omega
        simp [hfalse]
    rw [hcnt (k + 1), hcnt k]
    norm_cast
    set S1 := (Finset.univ : Finset (Fin n)).filter
      (fun i => a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + (k + 1) ∧ i.1 + (k + 1) + b ≤ n - 1)
    set S0 := (Finset.univ : Finset (Fin n)).filter
      (fun i => a ≤ i.1 ∧ i.1 + a ≤ n - 1 ∧ b ≤ i.1 + k ∧ i.1 + k + b ≤ n - 1)
    by_cases hab : a ≤ b
    · have hmaps : ∀ i ∈ S1, ∃ hi : i.1 + 1 < n, (⟨i.1 + 1, hi⟩ : Fin n) ∈ S0 := by
        intro i hi
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨by omega, ?_⟩
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      let f : Fin n → Fin n := fun i => if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i
      have hsub : S1.image f ⊆ S0 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        rcases hmaps i hi with ⟨h1, hmem⟩
        simpa [f, h1] using hmem
      have hinj : Set.InjOn f S1 := by
        intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        rcases hmaps x hx with ⟨hx1, _⟩
        rcases hmaps y hy with ⟨hy1, _⟩
        simp only [f, hx1, hy1, ↓reduceDIte] at hxy
        exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
      calc S1.card = (S1.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S0.card := Finset.card_le_card hsub
    · have hsub : S1 ⊆ S0 := by
        intro i hi
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      exact Finset.card_le_card hsub
  have hRu_mono :
      (∑ i : Fin n, if h : i.1 + (k + 1) < n then u i * u ⟨i.1 + (k + 1), h⟩ else 0) ≤
      (∑ i : Fin n, if h : i.1 + k < n then u i * u ⟨i.1 + k, h⟩ else 0) := by
    have hexp : ∀ t : ℕ,
        (∑ i : Fin n, if h : i.1 + t < n then u i * u ⟨i.1 + t, h⟩ else 0) =
          ∑ a ∈ Finset.range (half + 1), ∑ b ∈ Finset.range (half + 1),
            w a * w b *
              (∑ i : Fin n, if h : i.1 + t < n then ind a i * ind b ⟨i.1 + t, h⟩ else 0) := by
      intro t
      have hpt : ∀ i : Fin n,
          (if h : i.1 + t < n then u i * u ⟨i.1 + t, h⟩ else 0) =
            ∑ a ∈ Finset.range (half + 1), ∑ b ∈ Finset.range (half + 1),
              w a * w b * (if h : i.1 + t < n then ind a i * ind b ⟨i.1 + t, h⟩ else 0) := by
        intro i
        by_cases h : i.1 + t < n
        · simp only [h, ↓reduceDIte]
          rw [hu_decomp i, hu_decomp ⟨i.1 + t, h⟩, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
        · simp [h]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.mul_sum]
    rw [hexp (k + 1), hexp k]
    apply Finset.sum_le_sum; intro a ha
    apply Finset.sum_le_sum; intro b hb
    have hwa := hw_nn a (by rw [Finset.mem_range] at ha; omega)
    have hwb := hw_nn b (by rw [Finset.mem_range] at hb; omega)
    exact mul_le_mul_of_nonneg_left (hind_mono a b) (mul_nonneg hwa hwb)
  have hRd_exp : ∀ t : ℕ, t < n →
      (∑ i : Fin n, if h : i.1 + t < n then d i * d ⟨i.1 + t, h⟩ else 0) =
        ((n - t : ℕ) : ℝ) * d_min ^ 2 +
        d_min * (∑ i : Fin n, if h : i.1 + t < n then u i else 0) +
        d_min * (∑ i : Fin n, if h : i.1 + t < n then u ⟨i.1 + t, h⟩ else 0) +
        (∑ i : Fin n, if h : i.1 + t < n then u i * u ⟨i.1 + t, h⟩ else 0) := by
    intro t ht
    have hpt : ∀ i : Fin n,
        (if h : i.1 + t < n then d i * d ⟨i.1 + t, h⟩ else 0) =
          (if i.1 + t < n then d_min ^ 2 else 0) +
          d_min * (if h : i.1 + t < n then u i else 0) +
          d_min * (if h : i.1 + t < n then u ⟨i.1 + t, h⟩ else 0) +
          (if h : i.1 + t < n then u i * u ⟨i.1 + t, h⟩ else 0) := by
      intro i
      by_cases h : i.1 + t < n
      · simp only [h, ↓reduceDIte, ↓reduceIte, u]; ring
      · simp [h]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 3
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 + t < n)).card = n - t := by
      have himg : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 + t < n)).image Fin.val =
          Finset.range (n - t) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    rw [hcard]
  rw [hRd_exp k (by omega), hRd_exp (k + 1) hk]
  have hlin1 : (∑ i : Fin n, if h : i.1 + (k + 1) < n then u i else 0) ≤
      (∑ i : Fin n, if h : i.1 + k < n then u i else 0) := by
    apply Finset.sum_le_sum; intro i _
    by_cases h1 : i.1 + (k + 1) < n
    · have h0 : i.1 + k < n := by omega
      simp [h1, h0]
    · by_cases h0 : i.1 + k < n
      · simp [h1, h0, hu_nn i]
      · simp [h1, h0]
  have hlin2 : (∑ i : Fin n, if h : i.1 + (k + 1) < n then u ⟨i.1 + (k + 1), h⟩ else 0) ≤
      (∑ i : Fin n, if h : i.1 + k < n then u ⟨i.1 + k, h⟩ else 0) := by
    have hshift : ∀ t : ℕ,
        (∑ i : Fin n, if h : i.1 + t < n then u ⟨i.1 + t, h⟩ else 0) =
          ∑ j : Fin n, if t ≤ j.1 then u j else 0 := by
      intro t
      have hfilt : (∑ i : Fin n, if h : i.1 + t < n then u ⟨i.1 + t, h⟩ else 0) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.1 + t < n),
            if h : i.1 + t < n then u ⟨i.1 + t, h⟩ else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp only [hnot, ↓reduceDIte]
      rw [hfilt, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i hi => ⟨i.1 + t, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1 - t, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by ext; dsimp; omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [hi, ↓reduceDIte]
    rw [hshift (k + 1), hshift k]
    apply Finset.sum_le_sum; intro j _
    split_ifs
    · exact le_rfl
    · omega
    · exact hu_nn j
    · exact le_rfl
  have hnt : ((n - k : ℕ) : ℝ) - ((n - (k + 1) : ℕ) : ℝ) = 1 := by
    have : n - k = n - (k + 1) + 1 := by omega
    rw [this]; push_cast; ring
  nlinarith

end ToeplitzPerm

