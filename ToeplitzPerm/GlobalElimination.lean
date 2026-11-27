import ToeplitzPerm.CapacityTheorem
import ToeplitzPerm.SwitchingContraction

/-!
# Spectral Bounds, Global Regime Elimination (Theorem B), and Exact Linear Drift (Theorem C)

We formalize Section 4 and the algebraic core of Section 7 with zero `sorry` and zero custom
`axiom` declarations (classical theorems `HLP371` and `EgorychevFalikman` are passed as explicit
`Prop` hypotheses):
* `eigval_abs_le_dobrushin`: for any column-stochastic matrix `P` with `colTV P j k ≤ θ`,
  every real eigenvalue `λ` on `1^⊥` satisfies `|λ| ≤ θ`.
* `abs_diff_cnd`: conditional negative semidefiniteness of `|i - j|` on `1^⊥`:
  `∑_{i, j} x_i x_j |i - j| = -2 * ∑_k (∑_{i ≤ k} x_i)^2 ≤ 0`.
* `P0_quadForm_le_on_orth_d0`: for every `y ⊥ d₀`, `yᵀ P₀ y ≤ (64 / n^2) * ‖y‖₂²`.
* `neg_log_one_sub_le_linear`: `-Real.log (1 - x) ≤ (-Real.log (1 - θ) / θ) * x` on `[0, θ]`.
* `log_128_div_3_lt`: certified rational proof that `Real.log (128 / 3) < 125 / 32`.
* `prod_inv_one_sub_le_exp8`: for `|λ_k| ≤ 125 / 128` and `∑ |λ_k| ≤ 2`,
  `∏ k, (1 - |λ_k|)⁻¹ ≤ Real.exp 8`.
* `global_regime_elimination` (Theorem B(3)): for `m ≥ 1`, given `HLP371 m`, `EgorychevFalikman`,
  and the Wick–AM–GM bound `perm(P₀) ≤ exp 8 * (n! / n^n)`, every permutation `π` with
  `16 * (m + 1)^2 < Δ(π)` strictly satisfies `perm(T₀) < perm(T(π))`.
* `abel_sum_toeplitz_drift` & `linear_drift_ge`: exact Theorem C linear-drift lower bound
  `∑_{i, j} d₀_i d₀_j (T(π)_{i,j} - T₀_{i,j}) ≥ Δ(π) / (2 * m^2)` (zero external hypotheses!).
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-! ### 1. Dobrushin Spectral Bound `|λ| ≤ θ` -/

/-- For any matrix `P` whose columns have total variation distance `≤ θ`,
every real eigenvalue `λ` with eigenvector `x ≠ 0` satisfying `∑ j, x j = 0`
and `∀ i, ∑ j, P i j * x j = λ * x i` satisfies `|λ| ≤ θ`. -/
theorem eigval_abs_le_dobrushin {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ}
    (hTV : ∀ j k : Fin n, colTV P j k ≤ θ)
    {x : Fin n → ℝ} (hx_ne : ∃ j, x j ≠ 0) (hx_sum : ∑ j, x j = 0)
    {lam : ℝ} (heig : ∀ i, ∑ j, P i j * x j = lam * x i) :
    |lam| ≤ θ := by
  let xp : Fin n → ℝ := fun j => max (x j) 0
  let xm : Fin n → ℝ := fun j => max (-x j) 0
  have hxp_nn : ∀ j, 0 ≤ xp j := fun j => le_max_right _ _
  have hxm_nn : ∀ j, 0 ≤ xm j := fun j => le_max_right _ _
  have hx_sub : ∀ j, x j = xp j - xm j := by
    intro j; unfold xp xm
    rcases le_total (x j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hx_abs : ∀ j, |x j| = xp j + xm j := by
    intro j; unfold xp xm
    rcases le_total (x j) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  set A : ℝ := ∑ j, xp j
  have hA_eq : ∑ j, xm j = A := by
    have h1 : ∑ j, (xp j - xm j) = 0 := by
      simp_rw [← hx_sub]; exact hx_sum
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hsum_abs : ∑ j, |x j| = 2 * A := by
    simp_rw [hx_abs, Finset.sum_add_distrib, hA_eq]; ring
  have hA_pos : 0 < A := by
    rcases hx_ne with ⟨j₀, hj₀⟩
    have hpos : 0 < ∑ j, |x j| :=
      Finset.sum_pos' (fun j _ => abs_nonneg (x j)) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
    linarith
  -- Key coupling identity: A * (P x)_i = ∑_{j, k} (P i j - P i k) * xp j * xm k
  have hcoup : ∀ i : Fin n, A * (∑ j, P i j * x j) =
      ∑ j : Fin n, ∑ k : Fin n, (P i j - P i k) * xp j * xm k := by
    intro i
    have h1 : ∀ j k : Fin n,
        (P i j - P i k) * xp j * xm k =
          (P i j * xp j) * xm k - xp j * (P i k * xm k) := fun j k => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA_eq]
    have h2 : (∑ j, P i j * xp j) * A - A * (∑ k, P i k * xm k) =
        A * ∑ j, P i j * (xp j - xm j) := by
      have h3 : (∑ j, P i j * xp j) * A = ∑ j, A * (P i j * xp j) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      have h4 : A * ∑ k, P i k * xm k = ∑ j, A * (P i j * xm j) := by
        rw [Finset.mul_sum]
      rw [h3, h4, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h2]
    congr 1
    apply Finset.sum_congr rfl; intro j _; rw [← hx_sub j]
  -- Take absolute values and sum over i
  have hmain : A * (|lam| * (2 * A)) ≤ 2 * θ * A ^ 2 := by
    calc A * (|lam| * (2 * A))
        = ∑ i : Fin n, A * |lam * x i| := by
          rw [← hsum_abs, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [abs_mul]
      _ = ∑ i : Fin n, |A * ∑ j, P i j * x j| := by
          apply Finset.sum_congr rfl; intro i _
          rw [heig i, abs_mul, abs_mul, abs_of_pos hA_pos, abs_mul]
      _ = ∑ i : Fin n, |∑ j : Fin n, ∑ k : Fin n, (P i j - P i k) * xp j * xm k| := by
          apply Finset.sum_congr rfl; intro i _; rw [hcoup i]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |(P i j - P i k) * xp j * xm k| := by
          apply Finset.sum_le_sum; intro i _
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, |P i j - P i k|) * (xp j * xm k) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [abs_mul, abs_mul, abs_of_nonneg (hxp_nn j), abs_of_nonneg (hxm_nn k)]
          ring
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, (2 * θ) * (xp j * xm k) := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro k _
          have h2tv : ∑ i : Fin n, |P i j - P i k| ≤ 2 * θ := by
            have := hTV j k; unfold colTV at this; linarith
          exact mul_le_mul_of_nonneg_right h2tv (mul_nonneg (hxp_nn j) (hxm_nn k))
      _ = 2 * θ * A ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hA_eq]
          ring
  have hA2_pos : 0 < 2 * A ^ 2 := by positivity
  nlinarith

/-! ### 2. Conditional Negative Semidefiniteness of `|i - j|` and Quadratic Form Bound on `P₀` -/

/-- Exact identity for conditional negative semidefiniteness of `|i - j|`:
for any `x : Fin n → ℝ` with `∑ i, x i = 0`,
`∑_{i, j} x i * x j * |i - j| = -2 * ∑_{k < n} (∑_{i ≤ k} x i)^2 ≤ 0`. -/
theorem abs_diff_cnd {n : ℕ} {x : Fin n → ℝ} (hx : ∑ i, x i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, x i * x j * (natDist i.1 j.1 : ℝ) =
      -2 * ∑ k ∈ Finset.range n, (∑ i : Fin n, if i.1 ≤ k then x i else 0) ^ 2 := by
  have hker : ∀ i j : Fin n,
      (natDist i.1 j.1 : ℝ) =
        ∑ k ∈ Finset.range n,
          ((if i.1 ≤ k then (1 : ℝ) else 0) + (if j.1 ≤ k then (1 : ℝ) else 0) -
            2 * (if i.1 ≤ k then (1 : ℝ) else 0) * (if j.1 ≤ k then (1 : ℝ) else 0)) := by
    intro i j
    have hpt : ∀ k : ℕ,
        ((if i.1 ≤ k then (1 : ℝ) else 0) + (if j.1 ≤ k then (1 : ℝ) else 0) -
          2 * (if i.1 ≤ k then (1 : ℝ) else 0) * (if j.1 ≤ k then (1 : ℝ) else 0)) =
        if (i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1) then 1 else 0 := by
      intro k
      by_cases hi : i.1 ≤ k <;> by_cases hj : j.1 ≤ k
      · have hnot : ¬ ((i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1)) := by omega
        simp only [hnot, ↓reduceIte]
        simp only [hi, hj, ↓reduceIte]; ring
      · have hyes : (i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1) := Or.inl ⟨hi, by omega⟩
        simp only [hyes, ↓reduceIte]
        simp only [hi, hj, ↓reduceIte]; ring
      · have hyes : (i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1) := Or.inr ⟨hj, by omega⟩
        simp only [hyes, ↓reduceIte]
        simp only [hi, hj, ↓reduceIte]; ring
      · have hnot : ¬ ((i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1)) := by omega
        simp only [hnot, ↓reduceIte]
        simp only [hi, hj, ↓reduceIte]; ring
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.range n).filter (fun k => (i.1 ≤ k ∧ k < j.1) ∨ (j.1 ≤ k ∧ k < i.1)) =
        Finset.Ico (min i.1 j.1) (max i.1 j.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hi := i.2; have hj := j.2
      omega
    rw [hfilt, Nat.card_Ico]
    have hdist : max i.1 j.1 - min i.1 j.1 = natDist i.1 j.1 := by unfold natDist; omega
    rw [hdist]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * x j * (natDist i.1 j.1 : ℝ) =
      ∑ k ∈ Finset.range n, ∑ i : Fin n, ∑ j : Fin n,
        (x i * x j * (if i.1 ≤ k then 1 else 0) +
         x i * x j * (if j.1 ≤ k then 1 else 0) -
         2 * (if i.1 ≤ k then x i else 0) * (if j.1 ≤ k then x j else 0)) := by
    trans (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.range n,
        (x i * x j * (if i.1 ≤ k then 1 else 0) +
         x i * x j * (if j.1 ≤ k then 1 else 0) -
         2 * (if i.1 ≤ k then x i else 0) * (if j.1 ≤ k then x j else 0)))
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hker i j, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hz1 : ∑ i : Fin n, ∑ j : Fin n, x i * x j * (if i.1 ≤ k then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have : ∑ j : Fin n, x i * x j * (if i.1 ≤ k then (1 : ℝ) else 0) =
        (x i * (if i.1 ≤ k then (1 : ℝ) else 0)) * ∑ j : Fin n, x j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, hx, mul_zero]
  have hz2 : ∑ i : Fin n, ∑ j : Fin n, x i * x j * (if j.1 ≤ k then (1 : ℝ) else 0) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    have : ∑ i : Fin n, x i * x j * (if j.1 ≤ k then (1 : ℝ) else 0) =
        (x j * (if j.1 ≤ k then (1 : ℝ) else 0)) * ∑ i : Fin n, x i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hx, mul_zero]
  have hsq : ∑ i : Fin n, ∑ j : Fin n,
      2 * (if i.1 ≤ k then x i else 0) * (if j.1 ≤ k then x j else 0) =
      2 * (∑ i : Fin n, if i.1 ≤ k then x i else 0) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hz1, hz2, hsq]
  ring

/-- Quadratic form upper bound on `P₀` for every vector `y ⊥ d₀` (Section 4):
`yᵀ P₀ y ≤ (64 / n^2) * ∑_i y_i^2`.
By Courant–Fischer, this implies at most ONE eigenvalue of `P₀` on `1^⊥` can exceed `64 / n^2`. -/
theorem P0_quadForm_le_on_orth_d0 {m : ℕ} (hm : 1 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) {y : Fin (m + 1) → ℝ}
    (horth : ∑ i : Fin (m + 1), d0 i * y i = 0) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      y i * scaledMatrix (T0 m) d0 i j * y j ≤
    (64 / ((m + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (m + 1), y i ^ 2 := by
  -- T0 m i j = |i - j| + (if i = j then 1 else 0)
  have hT0_split : ∀ i j : Fin (m + 1),
      T0 m i j = (natDist i.1 j.1 : ℝ) + if i = j then 1 else 0 := by
    intro i j; rw [T0_apply]
    split_ifs with h
    · subst h; simp [natDist_self]
    · simp
  have hexp : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), y i * scaledMatrix (T0 m) d0 i j * y j =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (d0 i * y i) * (d0 j * y j) * (natDist i.1 j.1 : ℝ)) +
      ∑ i : Fin (m + 1), d0 i ^ 2 * y i ^ 2 := by
    have hpt : ∀ i j : Fin (m + 1),
        y i * scaledMatrix (T0 m) d0 i j * y j =
          (d0 i * y i) * (d0 j * y j) * (natDist i.1 j.1 : ℝ) +
          if i = j then d0 i ^ 2 * y i ^ 2 else 0 := by
      intro i j
      unfold scaledMatrix
      rw [hT0_split i j]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _; simp
  rw [hexp, abs_diff_cnd horth]
  have hcnd_nonpos : -2 * ∑ k ∈ Finset.range (m + 1),
      (∑ i : Fin (m + 1), if i.1 ≤ k then d0 i * y i else 0) ^ 2 ≤ 0 := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
        (∑ i : Fin (m + 1), if i.1 ≤ k then d0 i * y i else 0) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hdiag_le : ∑ i : Fin (m + 1), d0 i ^ 2 * y i ^ 2 ≤
      (64 / ((m + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (m + 1), y i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hdi := d_lt_eight_div_n hm 1 hd0 i
    have hdi_sq : d0 i ^ 2 ≤ 64 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : d0 i ^ 2 ≤ (8 / ((m + 1 : ℕ) : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [hd0.1 i, show (0 : ℝ) < 8 / ((m + 1 : ℕ) : ℝ) by positivity])
          (le_of_lt hdi)
      calc d0 i ^ 2 ≤ (8 / ((m + 1 : ℕ) : ℝ)) ^ 2 := h1
        _ = 64 / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hdi_sq (sq_nonneg _)
  linarith

/-! ### 3. Spectral Product Bound `∏ (1 - |λ_k|)⁻¹ ≤ exp 8` -/

/-- Secant upper bound on the convex function `x ↦ -log(1 - x)` on `[0, θ]`:
for `0 < θ < 1` and `0 ≤ x ≤ θ`, `-Real.log (1 - x) ≤ (-Real.log (1 - θ) / θ) * x`. -/
theorem neg_log_one_sub_le_linear {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx0 : 0 ≤ x) (hxθ : x ≤ θ) :
    -Real.log (1 - x) ≤ (-Real.log (1 - θ) / θ) * x := by
  set t : ℝ := x / θ
  have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hθ0)
  have ht1 : t ≤ 1 := (div_le_one hθ0).mpr hxθ
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum : (1 - t) + t = 1 := by ring
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1mt ht0 zero_le_one
    (le_of_lt h1mθ_pos) hsum
  have hlin : (1 - t) * 1 + t * (1 - θ) = 1 - x := by
    unfold t; field_simp [ne_of_gt hθ0]; ring
  rw [hlin, Real.one_rpow, one_mul] at hamgm
  have hpow_pos : 0 < (1 - θ) ^ t := Real.rpow_pos_of_pos h1mθ_pos t
  have hlog := Real.log_le_log hpow_pos hamgm
  rw [Real.log_rpow h1mθ_pos] at hlog
  have hrew : (-Real.log (1 - θ) / θ) * x = -(t * Real.log (1 - θ)) := by
    unfold t; ring
  linarith

/-- Certified elementary numerical bound: `Real.log (128 / 3) < 125 / 32`.
Proved using only `Real.add_one_le_exp` and 6 squaring steps (zero numerical axioms). -/
theorem log_128_div_3_lt : Real.log (128 / 3 : ℝ) < 125 / 32 := by
  have h1 : (2173 / 2048 : ℝ) ≤ Real.exp (125 / 2048) := by
    have := Real.add_one_le_exp (125 / 2048 : ℝ)
    linarith
  have hsq : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ Real.exp t → b ≤ a ^ 2 → b ≤ Real.exp (2 * t) := by
    intro a b t ha hat hba
    have he2 : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [he2]
    exact le_trans hba (pow_le_pow_left₀ ha hat 2)
  have h2 : (9 / 8 : ℝ) ≤ Real.exp (125 / 1024) := by
    have := hsq (by norm_num) h1 (show (9 / 8 : ℝ) ≤ (2173 / 2048) ^ 2 by norm_num)
    convert this using 2; norm_num
  have h3 : (81 / 64 : ℝ) ≤ Real.exp (125 / 512) := by
    have := hsq (by norm_num) h2 (show (81 / 64 : ℝ) ≤ (9 / 8) ^ 2 by norm_num)
    convert this using 2; norm_num
  have h4 : (8 / 5 : ℝ) ≤ Real.exp (125 / 256) := by
    have := hsq (by norm_num) h3 (show (8 / 5 : ℝ) ≤ (81 / 64) ^ 2 by norm_num)
    convert this using 2; norm_num
  have h5 : (64 / 25 : ℝ) ≤ Real.exp (125 / 128) := by
    have := hsq (by norm_num) h4 (show (64 / 25 : ℝ) ≤ (8 / 5) ^ 2 by norm_num)
    convert this using 2; norm_num
  have h6 : (131 / 20 : ℝ) ≤ Real.exp (125 / 64) := by
    have := hsq (by norm_num) h5 (show (131 / 20 : ℝ) ≤ (64 / 25) ^ 2 by norm_num)
    convert this using 2; norm_num
  have h7 : (17161 / 400 : ℝ) ≤ Real.exp (125 / 32) := by
    have := hsq (by norm_num) h6 (show (17161 / 400 : ℝ) ≤ (131 / 20) ^ 2 by norm_num)
    convert this using 2; norm_num
  have hlt : (128 / 3 : ℝ) < Real.exp (125 / 32) := by linarith
  have hlog := Real.log_lt_log (by norm_num) hlt
  rwa [Real.log_exp] at hlog

/-- Theorem B(2) spectral product bound:
for any real numbers `λ : Fin m → ℝ` satisfying `|λ k| ≤ 125 / 128` and `∑ k, |λ k| ≤ 2`,
`∏ k, (1 - |λ k|)⁻¹ ≤ Real.exp 8`. -/
theorem prod_inv_one_sub_le_exp8 {m : ℕ} {lam : Fin m → ℝ}
    (hmax : ∀ k, |lam k| ≤ 125 / 128) (hsum : ∑ k, |lam k| ≤ 2) :
    ∏ k : Fin m, (1 - |lam k|)⁻¹ ≤ Real.exp 8 := by
  have hpos : ∀ k, 0 < 1 - |lam k| := fun k => by linarith [hmax k]
  have hprod_pos : 0 < ∏ k : Fin m, (1 - |lam k|)⁻¹ :=
    Finset.prod_pos (fun k _ => inv_pos.mpr (hpos k))
  rw [← Real.log_le_iff_le_exp hprod_pos,
    Real.log_prod (fun k _ => ne_of_gt (inv_pos.mpr (hpos k)))]
  simp_rw [Real.log_inv]
  have hθ0 : (0 : ℝ) < 125 / 128 := by norm_num
  have hθ1 : (125 / 128 : ℝ) < 1 := by norm_num
  have hterm : ∀ k : Fin m, -Real.log (1 - |lam k|) ≤
      (-Real.log (1 - 125 / 128) / (125 / 128)) * |lam k| := fun k =>
    neg_log_one_sub_le_linear hθ0 hθ1 (abs_nonneg _) (hmax k)
  have hlog_eq : -Real.log (1 - (125 / 128 : ℝ)) = Real.log (128 / 3 : ℝ) := by
    have h1 : (1 - (125 / 128 : ℝ)) = (128 / 3 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.log_inv, neg_neg]
  have hslope_le : -Real.log (1 - (125 / 128 : ℝ)) / (125 / 128) ≤ 4 := by
    rw [hlog_eq]
    have hlt := log_128_div_3_lt
    linarith
  have hslope_nn : 0 ≤ -Real.log (1 - (125 / 128 : ℝ)) / (125 / 128) := by
    rw [hlog_eq]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  calc ∑ k : Fin m, -Real.log (1 - |lam k|)
      ≤ ∑ k : Fin m, (-Real.log (1 - 125 / 128) / (125 / 128)) * |lam k| :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = (-Real.log (1 - 125 / 128) / (125 / 128)) * ∑ k : Fin m, |lam k| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * 2 := mul_le_mul hslope_le hsum (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
    _ = 8 := by norm_num

/-! ### 4. Theorem B(3): Global Regime Elimination (`Δ(π) > 16 n^2`) -/

/-- Egorychev–Falikman theorem (1981, van der Waerden permanent conjecture):
every `n × n` doubly stochastic matrix `P` satisfies `perm(P) ≥ n! / n^n`. -/
def EgorychevFalikman (n : ℕ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic P →
    (Nat.factorial n : ℝ) / (n : ℝ) ^ n ≤ P.permanent

/-- Theorem B(3) (Global Regime Elimination):
For any `m ≥ 1` (`n = m + 1`), assuming `HLP371 m`, `EgorychevFalikman (m + 1)`, and the
Wick–AM–GM bound `perm(P₀) ≤ exp 8 * (n! / n^n)` (which holds for all `n ≥ 24` by
`prod_inv_one_sub_le_exp8`), every permutation `π` with `16 * (m + 1)^2 < Δ(π)` satisfies
`perm(T₀) < perm(T(π))`. -/
theorem global_regime_elimination {m : ℕ} (hm : 1 ≤ m)
    (hHLP : HLP371 m) (hEF : EgorychevFalikman (m + 1))
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hP0_ub : (scaledMatrix (T0 m) d0).permanent ≤
      Real.exp 8 * ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)))
    (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d)
    (hDelta : 16 * ((m + 1 : ℕ) : ℤ) ^ 2 < quadDisp π) :
    (T0 m).permanent < (toeplitzMatrix π).permanent := by
  -- Step 1: log(cap(T(π)) / cap(T0)) ≥ Δ(π) / (2 * m^2) > 8
  have hlog := log_cap_ratio_ge hm hHLP π hd
  have hDelta_r : 16 * ((m + 1 : ℕ) : ℝ) ^ 2 < (quadDisp π : ℝ) := by exact_mod_cast hDelta
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hgt8 : (8 : ℝ) < (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (m : ℝ) ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog_gt8 : (8 : ℝ) < Real.log (cap (toeplitzMatrix π) / cap (T0 m)) :=
    lt_of_lt_of_le hgt8 hlog
  -- Step 2: cap(T0) * exp 8 < cap(T(π))
  have hcap_T0_eq : cap (T0 m) = ∏ i : Fin (m + 1), (d0 i ^ 2)⁻¹ :=
    cap_eq_prod_inv_sq (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0
  have hcap_pi_eq : cap (toeplitzMatrix π) = ∏ i : Fin (m + 1), (d i ^ 2)⁻¹ :=
    cap_eq_prod_inv_sq (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd
  have hcap_T0_pos : 0 < cap (T0 m) := by
    rw [hcap_T0_eq]
    exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd0.1 i)))
  have hcap_pi_pos : 0 < cap (toeplitzMatrix π) := by
    rw [hcap_pi_eq]
    exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd.1 i)))
  have hexp_lt : Real.exp 8 < cap (toeplitzMatrix π) / cap (T0 m) := by
    have h1 := Real.exp_lt_exp.mpr hlog_gt8
    rwa [Real.exp_log (div_pos hcap_pi_pos hcap_T0_pos)] at h1
  have hcap_strict : cap (T0 m) * Real.exp 8 < cap (toeplitzMatrix π) := by
    rwa [lt_div_iff₀ hcap_T0_pos, mul_comm] at hexp_lt
  -- Step 3: Compare permanents via perm(A) = cap(A) * perm(P) and Egorychev–Falikman
  have hperm_T0 : (T0 m).permanent = cap (T0 m) * (scaledMatrix (T0 m) d0).permanent := by
    rw [hcap_T0_eq]
    exact permanent_eq_prod_inv_sq_mul_scaled (T0 m) d0 (fun i => ne_of_gt (hd0.1 i))
  have hperm_pi : (toeplitzMatrix π).permanent =
      cap (toeplitzMatrix π) * (scaledMatrix (toeplitzMatrix π) d).permanent := by
    rw [hcap_pi_eq]
    exact permanent_eq_prod_inv_sq_mul_scaled (toeplitzMatrix π) d (fun i => ne_of_gt (hd.1 i))
  have hPpi_ds : IsDoublyStochastic (scaledMatrix (toeplitzMatrix π) d) :=
    isDoublyStochastic_scaledMatrix (toeplitzMatrix_symm π)
      (fun i j => le_of_lt (toeplitzMatrix_pos π i j)) hd
  have hEF_pi := hEF (scaledMatrix (toeplitzMatrix π) d) hPpi_ds
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
    apply div_pos
    · exact_mod_cast Nat.factorial_pos (m + 1)
    · positivity
  rw [hperm_T0, hperm_pi]
  calc cap (T0 m) * (scaledMatrix (T0 m) d0).permanent
      ≤ cap (T0 m) * (Real.exp 8 * ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hP0_ub (le_of_lt hcap_T0_pos)
    _ = (cap (T0 m) * Real.exp 8) * ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
        ring
    _ < cap (toeplitzMatrix π) * ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) :=
        mul_lt_mul_of_pos_right hcap_strict hfac_pos
    _ ≤ cap (toeplitzMatrix π) * (scaledMatrix (toeplitzMatrix π) d).permanent :=
        mul_le_mul_of_nonneg_left hEF_pi (le_of_lt hcap_pi_pos)

/-! ### 5. Exact Abel Summation & Theorem C Linear Drift Lower Bound (0 External Hypotheses!) -/

/-- Exact Abel summation for Toeplitz band weights against `(π d - d)`:
for any `β : Fin m → ℝ`,
`∑ d, ((π d).1 - d.1) * β d = ∑ k ∈ range (m - 1), (β ⟨k, _⟩ - β ⟨k+1, _⟩) * F(k + 1)`.
If `c ≤ β k - β (k + 1)` for every `k + 1 < m`, then `c * Δ(π) ≤ ∑ d, ((π d).1 - d.1) * β d`. -/
theorem abel_sum_toeplitz_drift {m : ℕ} (π : Equiv.Perm (Fin m)) (β : Fin m → ℝ) {c : ℝ}
    (hgap : ∀ (k : ℕ) (hk : k + 1 < m), c ≤ β ⟨k, by omega⟩ - β ⟨k + 1, hk⟩) :
    c * (quadDisp π : ℝ) ≤
      ∑ d : Fin m, (((π d).1 : ℝ) - (d.1 : ℝ)) * β d := by
  cases m with
  | zero => simp [quadDisp]
  | succ r =>
    let F : ℕ → ℝ := fun k => (prefixExcess π k : ℝ)
    have hF0 : F 0 = 0 := by simp [F]
    have hFm : F (r + 1) = 0 := by
      simp [F, prefixExcess_eq_zero_of_ge π le_rfl]
    have hF_nn : ∀ k, 0 ≤ F k := fun k => by unfold F; exact_mod_cast prefixExcess_nonneg π k
    have hF_diff : ∀ k : ℕ, (hk : k < r + 1) →
        F (k + 1) - F k = ((π ⟨k, hk⟩).1 : ℝ) - (k : ℝ) := by
      intro k hk
      unfold F prefixExcess
      rw [Int.cast_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ d : Fin (r + 1),
          ((if d.1 < k + 1 then ((π d).1 : ℤ) - (d.1 : ℤ) else 0 : ℤ) : ℝ) -
          ((if d.1 < k then ((π d).1 : ℤ) - (d.1 : ℤ) else 0 : ℤ) : ℝ) =
            if d = ⟨k, hk⟩ then ((π d).1 : ℝ) - (d.1 : ℝ) else 0 := by
        intro d
        by_cases heq : d = ⟨k, hk⟩
        · subst heq; simp
        · have hv : d.1 ≠ k := fun h => heq (Fin.ext h)
          have hiff : d.1 < k + 1 ↔ d.1 < k := by omega
          simp [heq, hiff]
      simp_rw [hterm]
      simp
    let f : ℕ → ℝ := fun k => if hk : k < r + 1 then β ⟨k, hk⟩ else 0
    have hlhs : ∑ d : Fin (r + 1), (((π d).1 : ℝ) - (d.1 : ℝ)) * β d =
        ∑ k ∈ Finset.range (r + 1), f k * (F (k + 1) - F k) := by
      let g : ℕ → ℝ := fun k =>
        if hk : k < r + 1 then (((π ⟨k, hk⟩).1 : ℝ) - (k : ℝ)) * β ⟨k, hk⟩ else 0
      have h1 : ∑ d : Fin (r + 1), (((π d).1 : ℝ) - (d.1 : ℝ)) * β d =
          ∑ d : Fin (r + 1), g d.1 :=
        Finset.sum_congr rfl (fun d _ => by simp only [g, d.2, ↓reduceDIte])
      rw [h1, Fin.sum_univ_eq_sum_range g (r + 1)]
      apply Finset.sum_congr rfl; intro k hk
      have hlt : k < r + 1 := Finset.mem_range.mp hk
      simp only [g, f, hlt, ↓reduceDIte, hF_diff k hlt]; ring
    rw [hlhs, sum_range_abel f F hF0 r, hFm, mul_zero, zero_add]
    have hDelta_eq : (quadDisp π : ℝ) = ∑ k ∈ Finset.range r, F (k + 1) := by
      rw [quadDisp_eq_sum_prefixExcess, Finset.sum_range_succ,
        prefixExcess_eq_zero_of_ge π le_rfl, add_zero, Int.cast_sum]
    rw [hDelta_eq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    have h1 : k < r + 1 := by omega
    have h2 : k + 1 < r + 1 := by omega
    simp only [f, h1, h2, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_right (hgap k h2) (hF_nn (k + 1))

/-- Theorem C Exact First-Order Linear Drift Lower Bound (Section 7, Lemma 7.1 Part 1 + Abel sum):
For every `m ≥ 1`, every `π : Equiv.Perm (Fin m)`, and any symmetric unimodal Sinkhorn scaling `d0`
of `T0 m`, the exact linear capacity drift satisfies
`(quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤ ∑ i, ∑ j, d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j)`.
Proved with **zero** external hypotheses! -/
theorem linear_drift_ge {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m))
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hsym : ∀ i : Fin (m + 1), d0 i = d0 (Fin.rev i)) :
    (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) := by
  let β : Fin m → ℝ := fun d =>
    2 * ∑ i : Fin (m + 1),
      if h : i.1 + (d.1 + 1) < m + 1 then d0 i * d0 ⟨i.1 + (d.1 + 1), h⟩ else 0
  have hband : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) =
      ∑ d : Fin m, (((π d).1 : ℝ) - (d.1 : ℝ)) * β d := by
    have hdiag_zero : ∀ i : Fin (m + 1), toeplitzMatrix π i i - T0 m i i = 0 := by
      intro i; simp [T0, toeplitzMatrix]
    have hsym_pair : ∀ i j : Fin (m + 1),
        d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) =
        d0 j * d0 i * (toeplitzMatrix π j i - T0 m j i) := by
      intro i j; unfold T0; rw [toeplitzMatrix_symm π i j, toeplitzMatrix_symm 1 i j]; ring
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) =
        2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.1 < j.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0 := by
      have hdecomp : ∀ i j : Fin (m + 1),
          d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) =
            (if i.1 < j.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0) +
            (if j.1 < i.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0) := by
        intro i j
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · have hnot : ¬ j.1 < i.1 := by omega
          simp only [h, hnot, ↓reduceIte, add_zero]
        · have heq : i = j := Fin.ext h
          subst heq
          rw [hdiag_zero i, mul_zero]
          have hlt : ¬ i.1 < i.1 := Nat.lt_irrefl _
          simp only [hlt, ↓reduceIte, add_zero]
        · have hnot : ¬ i.1 < j.1 := by omega
          simp only [h, hnot, ↓reduceIte, zero_add]
      trans (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((if i.1 < j.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0) +
           (if j.1 < i.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0)))
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact hdecomp i j
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if j.1 < i.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i.1 < j.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hsym_pair j i]
      rw [hswap]; ring
    rw [hsplit]
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if i.1 < j.1 then d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) else 0) =
        ∑ d : Fin m, if h : i.1 + (d.1 + 1) < m + 1 then
          (((π d).1 : ℝ) - (d.1 : ℝ)) * (d0 i * d0 ⟨i.1 + (d.1 + 1), h⟩) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      have hrhs_filt :
          (∑ d : Fin m, if h : i.1 + (d.1 + 1) < m + 1 then
            (((π d).1 : ℝ) - (d.1 : ℝ)) * (d0 i * d0 ⟨i.1 + (d.1 + 1), h⟩) else 0) =
          ∑ d ∈ (Finset.univ : Finset (Fin m)).filter (fun d => i.1 + (d.1 + 1) < m + 1),
            if h : i.1 + (d.1 + 1) < m + 1 then
              (((π d).1 : ℝ) - (d.1 : ℝ)) * (d0 i * d0 ⟨i.1 + (d.1 + 1), h⟩) else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp only [hnot, ↓reduceDIte]
      rw [hrhs_filt]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - i.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact ⟨⟨i.1 + (d.1 + 1), hd⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by ext; dsimp; omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : i.1 + (j.1 - i.1 - 1 + 1) < m + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hj_eq : (⟨i.1 + (j.1 - i.1 - 1 + 1), hlt⟩ : Fin (m + 1)) = j := by
          ext; dsimp; omega
        rw [hj_eq]
        have hne : i ≠ j := fun h => by subst h; omega
        have hdist : ∀ (h : i ≠ j), distIdx h = ⟨j.1 - i.1 - 1, by omega⟩ := fun _ => by
          ext; simp only [distIdx, natDist]; omega
        have hdiff_val : toeplitzMatrix π i j - T0 m i j =
            ((π ⟨j.1 - i.1 - 1, by omega⟩).1 : ℝ) - ((j.1 - i.1 - 1 : ℕ) : ℝ) := by
          unfold T0 toeplitzMatrix
          simp only [hne, ↓reduceDIte, Equiv.Perm.one_apply, hdist]
          ring
        rw [hdiff_val]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    unfold β
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> ring
  rw [hband]
  have hd0_unim : ∀ i j : Fin (m + 1), i.1 ≤ j.1 → 2 * j.1 ≤ m → d0 i ≤ d0 j := by
    intro i j hij hjm
    have hind : ∀ r : ℕ, ∀ x : Fin (m + 1), (hx : x.1 + r < m + 1) → 2 * (x.1 + r) ≤ m →
        d0 x ≤ d0 ⟨x.1 + r, hx⟩ := by
      intro r
      induction r with
      | zero => intro x _ _; simp
      | succ t iht =>
        intro x hx h2
        have hxt : x.1 + t < m + 1 := by omega
        have hstep : d0 ⟨x.1 + t, hxt⟩ < d0 ⟨x.1 + t + 1, by omega⟩ :=
          d0_strict_unimodal hd0 hsym ⟨x.1 + t, hxt⟩ (by omega) (by dsimp; omega)
        have h1 := iht x hxt (by omega)
        have heq : (⟨x.1 + t + 1, by omega⟩ : Fin (m + 1)) = ⟨x.1 + (t + 1), hx⟩ := by
          ext; dsimp; omega
        rw [heq] at hstep
        exact le_trans h1 (le_of_lt hstep)
    have hj_eq : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := by ext; dsimp; omega
    rw [hj_eq]
    exact hind (j.1 - i.1) i (by omega) (by omega)
  have hgap : ∀ (k : ℕ) (hk : k + 1 < m),
      (2 * (m : ℝ) ^ 2)⁻¹ ≤ β ⟨k, by omega⟩ - β ⟨k + 1, hk⟩ := by
    intro k hk
    have hautocorr := unimodal_autocorr_gap d0 ((2 * (m : ℝ))⁻¹) (by positivity)
      (d_ge_inv_two_m hm 1 hd0) hsym
      (fun i j h1 h2 => hd0_unim i j h1 (by omega)) (k + 1) (by omega)
    have hβ : β ⟨k, by omega⟩ - β ⟨k + 1, hk⟩ =
        2 * ((∑ i : Fin (m + 1), if h : i.1 + (k + 1) < m + 1 then
              d0 i * d0 ⟨i.1 + (k + 1), h⟩ else 0) -
             (∑ i : Fin (m + 1), if h : i.1 + (k + 1 + 1) < m + 1 then
              d0 i * d0 ⟨i.1 + (k + 1 + 1), h⟩ else 0)) := by
      unfold β; ring
    rw [hβ]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hcoef : (2 * (m : ℝ) ^ 2)⁻¹ = 2 * ((2 * (m : ℝ))⁻¹) ^ 2 := by
      field_simp
    linarith
  have hdrift := abel_sum_toeplitz_drift π β hgap
  rwa [← div_eq_inv_mul] at hdrift

end ToeplitzPerm
