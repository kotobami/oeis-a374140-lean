import ToeplitzPerm.SinkhornExistence
import ToeplitzPerm.WickBound

/-!
# Lemma 5.2: Quantitative Sinkhorn Perturbation & Segment Regularity in Regime 2

We prove every assertion of Lemma 5.2 (parts (i)–(vi)) completely unconditionally with explicit
power-of-2 constants for all `n = m + 1 ≥ 2^66` and all `π : Equiv.Perm (Fin m)` with
`1 ≤ quadDisp π ≤ 16 * n^2`.

To avoid fractional-exponent manipulation (`Real.rpow`), we introduce the algebraic roots
`a = Δ^(1/3)`, `b = n^(1/3)`, `s = √Δ`, `q = √n` satisfying `a^3 = Δ`, `b^3 = n`, `s^2 = Δ`,
`q^2 = n`; every bound then reduces to elementary polynomial inequalities over `ℝ`.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-! ### 0. Definitions & Algebraic Root Helpers -/

/-- The explicit threshold `N₀ = 2^66 = (2^22)^3 = (2^33)^2 ≈ 7.38 × 10¹⁹`. -/
def N0_threshold : ℕ := 2 ^ 66

/-- Scaled Toeplitz perturbation `E = D₀ (T(π) - T₀) D₀`. -/
def pertE {m : ℕ} (d0 : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => d0 i * (toeplitzMatrix π i j - T0 m i j) * d0 j

/-- Row sum of perturbation `ε_i = ∑_j E_{i,j}`. -/
def rowPert {m : ℕ} (d0 : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (m + 1), pertE d0 π i j

/-- Logarithmic Sinkhorn ratio `v_i = log(d_i / d₀_i)`. -/
noncomputable def logRatio {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  Real.log (d i / d0 i)

/-- Difference of Sinkhorn-scaled doubly stochastic matrices `X = P(π) - P₀`. -/
def matDiff {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => scaledMatrix (toeplitzMatrix π) d i j - scaledMatrix (T0 m) d0 i j

/-- Linear interpolation segment `P(t) = (1 - t) P₀ + t P(π) = P₀ + t X`. -/
def segMat {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (t : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    (1 - t) * scaledMatrix (T0 m) d0 i j + t * scaledMatrix (toeplitzMatrix π) d i j

lemma pertE_symm {m : ℕ} (d0 : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    pertE d0 π i j = pertE d0 π j i := by
  dsimp [pertE, T0]; rw [toeplitzMatrix_symm π i j, toeplitzMatrix_symm 1 i j]; ring

lemma matDiff_symm {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    matDiff d0 d π i j = matDiff d0 d π j i := by
  dsimp [matDiff, scaledMatrix, T0]; rw [toeplitzMatrix_symm π i j, toeplitzMatrix_symm 1 i j]; ring

lemma segMat_eq_add {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (t : ℝ)
    (i j : Fin (m + 1)) :
    segMat d0 d π t i j = scaledMatrix (T0 m) d0 i j + t * matDiff d0 d π i j := by
  dsimp [segMat, matDiff]; ring

lemma segMat_symm {m : ℕ} (d0 d : Fin (m + 1) → ℝ) (π : Equiv.Perm (Fin m)) (t : ℝ)
    (i j : Fin (m + 1)) :
    segMat d0 d π t i j = segMat d0 d π t j i := by
  rw [segMat_eq_add, segMat_eq_add, matDiff_symm]
  dsimp [scaledMatrix, T0]; rw [toeplitzMatrix_symm 1 i j]; ring

/-- Cube root `x^(1/3)` for nonnegative reals. -/
noncomputable def cbrtR (x : ℝ) : ℝ := x ^ ((1 : ℝ) / 3)

lemma cbrtR_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cbrtR x := Real.rpow_nonneg hx _

lemma cbrtR_pos {x : ℝ} (hx : 0 < x) : 0 < cbrtR x := Real.rpow_pos_of_pos hx _

lemma cbrtR_cube {x : ℝ} (hx : 0 ≤ x) : (cbrtR x) ^ 3 = x := by
  unfold cbrtR
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma cbrtR_le_of_le_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 3) :
    cbrtR x ≤ y := by
  by_contra hgt; push Not at hgt
  have h1 : y ^ 3 < (cbrtR x) ^ 3 := pow_lt_pow_left₀ hgt hy (by norm_num)
  rw [cbrtR_cube hx] at h1
  linarith

lemma le_cbrtR_of_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 3 ≤ x) :
    y ≤ cbrtR x := by
  by_contra hlt; push Not at hlt
  have h1 : (cbrtR x) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hlt (cbrtR_nonneg hx) (by norm_num)
  rw [cbrtR_cube hx] at h1
  linarith

/-- Elementary Cauchy–Schwarz inequality on `Finset`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa [Finset.sum_const, nsmul_eq_mul] using h

lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hnn1 : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : (∑ i ∈ s, f i * g i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]; exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Algebraic root relations in Regime 2 (`n ≥ 2^66`, `1 ≤ Δ ≤ 16 n²`). -/
lemma regime2_root_bounds {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let Δ : ℝ := (quadDisp π : ℝ)
    let a : ℝ := cbrtR Δ
    let b : ℝ := cbrtR n
    let s : ℝ := Real.sqrt Δ
    let q : ℝ := Real.sqrt n
    (2 ^ 22 : ℝ) ≤ b ∧ (2 ^ 33 : ℝ) ≤ q ∧
    a ≤ 3 * b ^ 2 ∧ a ^ 2 ≤ 2 * b * s ∧ s ≤ 4 * n ∧
    (∀ k : ℕ, (prefixExcess π k : ℝ) ≤ 3 * a ^ 2) := by
  intro n Δ a b s q
  have hn_ge : (2 ^ 66 : ℝ) ≤ n := by
    have : (2 ^ 66 : ℕ) ≤ m + 1 := hm
    dsimp [n]; exact_mod_cast this
  have hn_pos : 0 < n := by linarith
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℤ) < quadDisp π := by omega
    dsimp [Δ]; exact_mod_cast this
  have hΔ_le : Δ ≤ 16 * n ^ 2 := by dsimp [Δ, n]; exact_mod_cast hΔ2
  have ha3 : a ^ 3 = Δ := cbrtR_cube (le_of_lt hΔ_pos)
  have hb3 : b ^ 3 = n := cbrtR_cube (le_of_lt hn_pos)
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hq2 : q ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have ha_pos : 0 < a := cbrtR_pos hΔ_pos
  have hb_pos : 0 < b := cbrtR_pos hn_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hn_pos
  have hb_ge : (2 ^ 22 : ℝ) ≤ b :=
    le_cbrtR_of_cube_le (le_of_lt hn_pos) (by positivity) (by linarith [show ((2 ^ 22 : ℝ) ^ 3) = 2 ^ 66 by norm_num])
  have hq_ge : (2 ^ 33 : ℝ) ≤ q := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hn_pos)]
    linarith [show ((2 ^ 33 : ℝ) ^ 2) = 2 ^ 66 by norm_num]
  have ha_le : a ≤ 3 * b ^ 2 := by
    apply cbrtR_le_of_le_cube (le_of_lt hΔ_pos) (by positivity)
    have hcube : (3 * b ^ 2) ^ 3 = 27 * n ^ 2 := by rw [← hb3]; ring
    rw [hcube]; linarith
  have ha2_le : a ^ 2 ≤ 2 * b * s := by
    have hsq : (a ^ 2) ^ 2 ≤ (2 * b * s) ^ 2 := by
      have h1 : (a ^ 2) ^ 2 = a * Δ := by rw [← ha3]; ring
      have h2 : (2 * b * s) ^ 2 = 4 * b ^ 2 * Δ := by rw [mul_pow, mul_pow, hs2]; ring
      rw [h1, h2]
      have : a ≤ 4 * b ^ 2 := by linarith [sq_nonneg b]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hΔ_pos)
    exact le_of_sq_le_sq hsq (by positivity)
  have hs_le : s ≤ 4 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  have hF_le : ∀ k : ℕ, (prefixExcess π k : ℝ) ≤ 3 * a ^ 2 := by
    intro k
    have hcubeZ := prefixExcess_cube_le π k
    have hcubeR : (prefixExcess π k : ℝ) ^ 3 ≤ 16 * Δ ^ 2 := by dsimp [Δ]; exact_mod_cast hcubeZ
    have hFnn : 0 ≤ (prefixExcess π k : ℝ) := by exact_mod_cast prefixExcess_nonneg π k
    have h3 : (prefixExcess π k : ℝ) ^ 3 ≤ (3 * a ^ 2) ^ 3 := by
      have : (3 * a ^ 2) ^ 3 = 27 * Δ ^ 2 := by rw [← ha3]; ring
      rw [this]; linarith [sq_nonneg Δ]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ 3 * a ^ 2) (by norm_num : 3 ≠ 0)
    linarith
  exact ⟨hb_ge, hq_ge, ha_le, ha2_le, hs_le, hF_le⟩

/-! ### 1. Lemma 5.2(i): Norms of `E = D₀ (T(π) - T₀) D₀` -/

/-- Helper: sum over `i ≠ j` of `f (|i - j| - 1)` is at most `2 * ∑ d, f d` for nonnegative `f`. -/
private lemma sum_offdiag_le_two_mul {m : ℕ} (j : Fin (m + 1)) (f : Fin m → ℝ)
    (hf : ∀ d, 0 ≤ f d) :
    (∑ i : Fin (m + 1), if h : i = j then (0 : ℝ) else f (distIdx h)) ≤
      2 * ∑ d : Fin m, f d := by
  let SL := Finset.univ.filter (fun i : Fin (m + 1) => i.1 < j.1)
  let SR := Finset.univ.filter (fun i : Fin (m + 1) => j.1 < i.1)
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin (m + 1) => i ≠ j) = SL ∪ SR := by
    ext i; simp only [SL, SR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h; have : i.1 ≠ j.1 := fun heq => h (Fin.ext heq); omega
    · rintro (h | h) heq <;> (subst heq; omega)
  have hsplit : (∑ i : Fin (m + 1), if h : i = j then (0 : ℝ) else f (distIdx h)) =
      (∑ i ∈ SL, if h : i = j then (0 : ℝ) else f (distIdx h)) +
      (∑ i ∈ SR, if h : i = j then (0 : ℝ) else f (distIdx h)) := by
    have h0 : (∑ i : Fin (m + 1), if h : i = j then (0 : ℝ) else f (distIdx h)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i ≠ j),
          if h : i = j then (0 : ℝ) else f (distIdx h) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i = j <;> simp [h]
    rw [h0, hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hL : (∑ i ∈ SL, if h : i = j then (0 : ℝ) else f (distIdx h)) ≤ ∑ d : Fin m, f d := by
    have heq : (∑ i ∈ SL, if h : i = j then (0 : ℝ) else f (distIdx h)) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin m => d.1 < j.1), f d := by
      refine Finset.sum_bij (fun i hi =>
        ⟨j.1 - i.1 - 1, by have hlt : i.1 < j.1 := (Finset.mem_filter.mp hi).2; have := j.2; omega⟩)
        ?_ ?_ ?_ ?_
      · intro i hi
        have hlt : i.1 < j.1 := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro a ha b hb h
        have ha' : a.1 < j.1 := (Finset.mem_filter.mp ha).2
        have hb' : b.1 < j.1 := (Finset.mem_filter.mp hb).2
        have hv : j.1 - a.1 - 1 = j.1 - b.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro d hd
        have hlt : d.1 < j.1 := (Finset.mem_filter.mp hd).2
        refine ⟨⟨j.1 - d.1 - 1, by have := j.2; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i hi
        have hlt : i.1 < j.1 := (Finset.mem_filter.mp hi).2
        have hne : i ≠ j := fun h => by subst h; omega
        rw [dif_neg hne]
        congr 1; apply Fin.ext; dsimp [distIdx, natDist]; omega
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun d _ _ => hf d)
  have hR : (∑ i ∈ SR, if h : i = j then (0 : ℝ) else f (distIdx h)) ≤ ∑ d : Fin m, f d := by
    have heq : (∑ i ∈ SR, if h : i = j then (0 : ℝ) else f (distIdx h)) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin m => j.1 + d.1 + 1 < m + 1), f d := by
      refine Finset.sum_bij (fun i hi =>
        ⟨i.1 - j.1 - 1, by have hlt : j.1 < i.1 := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩)
        ?_ ?_ ?_ ?_
      · intro i hi
        have hlt : j.1 < i.1 := (Finset.mem_filter.mp hi).2
        have hi2 := i.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro a ha b hb h
        have ha' : j.1 < a.1 := (Finset.mem_filter.mp ha).2
        have hb' : j.1 < b.1 := (Finset.mem_filter.mp hb).2
        have hv : a.1 - j.1 - 1 = b.1 - j.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro d hd
        have hlt : j.1 + d.1 + 1 < m + 1 := (Finset.mem_filter.mp hd).2
        refine ⟨⟨j.1 + d.1 + 1, hlt⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i hi
        have hlt : j.1 < i.1 := (Finset.mem_filter.mp hi).2
        have hne : i ≠ j := fun h => by subst h; omega
        rw [dif_neg hne]
        congr 1; apply Fin.ext; dsimp [distIdx, natDist]; omega
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun d _ _ => hf d)
  linarith

private lemma toeplitz_sub_T0_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    toeplitzMatrix π i j - T0 m i j =
      if h : i = j then 0 else ((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ) := by
  unfold T0 toeplitzMatrix
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]; ring

/-- **Lemma 5.2(i)**: Entrywise, column `ℓ²`, Frobenius, and column `ℓ¹` bounds on `E`. -/
theorem lemma_5_2_i {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m))
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let s : ℝ := Real.sqrt (quadDisp π : ℝ)
    let q : ℝ := Real.sqrt n
    (∀ i j, |pertE d0 π i j| ≤ 96 * s / n ^ 2) ∧
    (∀ j, ∑ i : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤ (128 * s / n ^ 2) ^ 2) ∧
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤ (128 * s / (n * q)) ^ 2) ∧
    (∀ j, ∑ i : Fin (m + 1), |pertE d0 π i j| ≤ 64 * s / (n * q)) := by
  intro n s q
  have hn_pos : 0 < n := by positivity
  have hΔ_nn : (0 : ℝ) ≤ (quadDisp π : ℝ) := by exact_mod_cast quadDisp_nonneg π
  have hs2 : s ^ 2 = (quadDisp π : ℝ) := Real.sq_sqrt hΔ_nn
  have hq2 : q ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hd_lt : ∀ i, d0 i < 8 / n := d_lt_eight_div_n hm 1 hd0
  have hd_pos : ∀ i, 0 < d0 i := hd0.1
  have hsq_sum : ∑ d : Fin m, (((π d).1 : ℝ) - (d.1 : ℝ)) ^ 2 = 2 * (quadDisp π : ℝ) := by
    have hZ := two_mul_quadDisp_eq_sum_sq π
    have hR : (2 * quadDisp π : ℝ) = ∑ d : Fin m, ((↑(π d).1 - ↑d.1 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast hZ
    simpa [Int.cast_sub] using hR.symm
  -- 1. Entrywise bound |E i j| ≤ 96 * s / n^2
  have hinf : ∀ i j, |pertE d0 π i j| ≤ 96 * s / n ^ 2 := by
    intro i j
    dsimp [pertE]
    rw [toeplitz_sub_T0_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceDIte, mul_zero, zero_mul, abs_zero]; positivity
    · simp only [hij, ↓reduceDIte]
      have hterm_sq : (((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)) ^ 2 ≤ 2 * (quadDisp π : ℝ) := by
        rw [← hsq_sum]
        exact Finset.single_le_sum (f := fun d : Fin m => (((π d).1 : ℝ) - (d.1 : ℝ)) ^ 2)
          (fun d _ => sq_nonneg _) (Finset.mem_univ (distIdx hij))
      have habs_diff : |((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)| ≤ (3 / 2 : ℝ) * s := by
        have hsq : |((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)| ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
          rw [sq_abs, mul_pow, hs2]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      rw [abs_mul, abs_mul, abs_of_pos (hd_pos i), abs_of_pos (hd_pos j)]
      have hdd : d0 i * d0 j ≤ 64 / n ^ 2 := by
        have h1 := mul_le_mul (le_of_lt (hd_lt i)) (le_of_lt (hd_lt j)) (le_of_lt (hd_pos j)) (by positivity)
        calc d0 i * d0 j ≤ (8 / n) * (8 / n) := h1
          _ = 64 / n ^ 2 := by ring
      calc d0 i * |((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)| * d0 j
          = (d0 i * d0 j) * |((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)| := by ring
        _ ≤ (64 / n ^ 2) * ((3 / 2 : ℝ) * s) :=
            mul_le_mul hdd habs_diff (abs_nonneg _) (by positivity)
        _ = 96 * s / n ^ 2 := by ring
  -- 2. Column ℓ² bound
  have hcol2 : ∀ j, ∑ i : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤ (128 * s / n ^ 2) ^ 2 := by
    intro j
    have hpt : ∀ i : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤
        (64 / n ^ 2) ^ 2 * (if h : i = j then (0 : ℝ) else (((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ)) ^ 2) := by
      intro i
      dsimp [pertE]; rw [toeplitz_sub_T0_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceDIte]
        have hdd : d0 i * d0 j ≤ 64 / n ^ 2 := by
          have := mul_le_mul (le_of_lt (hd_lt i)) (le_of_lt (hd_lt j)) (le_of_lt (hd_pos j)) (by positivity)
          linarith [show (8 / n) * (8 / n) = 64 / n ^ 2 by ring]
        have hdd2 : (d0 i * d0 j) ^ 2 ≤ (64 / n ^ 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt (hd_pos i)) (le_of_lt (hd_pos j))) hdd 2
        calc (d0 i * (((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)) * d0 j) ^ 2
            = (d0 i * d0 j) ^ 2 * (((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)) ^ 2 := by ring
          _ ≤ (64 / n ^ 2) ^ 2 * (((π (distIdx hij)).1 : ℝ) - ((distIdx hij).1 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hdd2 (sq_nonneg _)
    calc ∑ i : Fin (m + 1), (pertE d0 π i j) ^ 2
        ≤ ∑ i : Fin (m + 1), (64 / n ^ 2) ^ 2 *
            (if h : i = j then (0 : ℝ) else (((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ)) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ = (64 / n ^ 2) ^ 2 * ∑ i : Fin (m + 1),
            (if h : i = j then (0 : ℝ) else (((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ)) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (64 / n ^ 2) ^ 2 * (2 * ∑ d : Fin m, (((π d).1 : ℝ) - (d.1 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_offdiag_le_two_mul j _ (fun _ => sq_nonneg _)) (sq_nonneg _)
      _ = (64 / n ^ 2) ^ 2 * (4 * (quadDisp π : ℝ)) := by rw [hsq_sum]; ring
      _ = (128 * s / n ^ 2) ^ 2 := by rw [div_pow, div_pow, mul_pow, hs2]; ring
  -- 3. Frobenius bound
  have hfrob : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤ (128 * s / (n * q)) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), (pertE d0 π i j) ^ 2
        ≤ ∑ _j : Fin (m + 1), (128 * s / n ^ 2) ^ 2 := Finset.sum_le_sum (fun j _ => hcol2 j)
      _ = n * (128 * s / n ^ 2) ^ 2 := by simp [n]
      _ = (128 * s / (n * q)) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, hq2]
          field_simp [ne_of_gt hn_pos]
  -- 4. Column ℓ¹ bound via Cauchy–Schwarz + ∑ d0_i^2 ≤ 16 / n
  have hcol1 : ∀ j, ∑ i : Fin (m + 1), |pertE d0 π i j| ≤ 64 * s / (n * q) := by
    intro j
    have hd_sum_sq : ∑ i : Fin (m + 1), d0 i ^ 2 ≤ 16 / n := by
      have hd_sum : ∑ i : Fin (m + 1), d0 i ≤ 2 := sum_d_le_two 1 hd0
      calc ∑ i : Fin (m + 1), d0 i ^ 2
          = ∑ i : Fin (m + 1), d0 i * d0 i := by apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ i : Fin (m + 1), (8 / n) * d0 i :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le_of_lt (hd_lt i)) (le_of_lt (hd_pos i)))
        _ = (8 / n) * ∑ i : Fin (m + 1), d0 i := (Finset.mul_sum _ _ _).symm
        _ ≤ (8 / n) * 2 := mul_le_mul_of_nonneg_left hd_sum (by positivity)
        _ = 16 / n := by ring
    have hdiff_sq : ∑ i : Fin (m + 1), (toeplitzMatrix π i j - T0 m i j) ^ 2 ≤ 4 * (quadDisp π : ℝ) := by
      have hrew : ∀ i : Fin (m + 1), (toeplitzMatrix π i j - T0 m i j) ^ 2 =
          if h : i = j then (0 : ℝ) else (((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ)) ^ 2 := by
        intro i; rw [toeplitz_sub_T0_apply]; split_ifs <;> simp
      simp_rw [hrew]
      calc ∑ i : Fin (m + 1), (if h : i = j then (0 : ℝ) else (((π (distIdx h)).1 : ℝ) - ((distIdx h).1 : ℝ)) ^ 2)
          ≤ 2 * ∑ d : Fin m, (((π d).1 : ℝ) - (d.1 : ℝ)) ^ 2 :=
            sum_offdiag_le_two_mul j _ (fun _ => sq_nonneg _)
        _ = 4 * (quadDisp π : ℝ) := by rw [hsq_sum]; ring
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => d0 i) (fun i => |toeplitzMatrix π i j - T0 m i j|)
    have hrew_sum : ∑ i : Fin (m + 1), |pertE d0 π i j| =
        d0 j * ∑ i : Fin (m + 1), d0 i * |toeplitzMatrix π i j - T0 m i j| := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      dsimp [pertE]; rw [abs_mul, abs_mul, abs_of_pos (hd_pos i), abs_of_pos (hd_pos j)]; ring
    rw [hrew_sum]
    have hsq1 : Real.sqrt (∑ i : Fin (m + 1), d0 i ^ 2) ≤ 4 / q := by
      rw [Real.sqrt_le_left (by positivity), div_pow, hq2]; norm_num; exact hd_sum_sq
    have hsq2 : Real.sqrt (∑ i : Fin (m + 1), |toeplitzMatrix π i j - T0 m i j| ^ 2) ≤ 2 * s := by
      simp_rw [sq_abs]
      rw [Real.sqrt_le_left (by positivity), mul_pow, hs2]; norm_num; exact hdiff_sq
    calc d0 j * ∑ i : Fin (m + 1), d0 i * |toeplitzMatrix π i j - T0 m i j|
        ≤ (8 / n) * (Real.sqrt (∑ i : Fin (m + 1), d0 i ^ 2) *
            Real.sqrt (∑ i : Fin (m + 1), |toeplitzMatrix π i j - T0 m i j| ^ 2)) :=
          mul_le_mul (le_of_lt (hd_lt j)) hcs
            (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (abs_nonneg _)))
            (by positivity)
      _ ≤ (8 / n) * ((4 / q) * (2 * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = 64 * s / (n * q) := by ring
  exact ⟨hinf, hcol2, hfrob, hcol1⟩

/-! ### 2. Lemma 5.2(ii): Abel-Summation Bounds on `ε = E · 1` -/

/-- Partial prefix sum of `(π(d) - d)` equals `prefixExcess π k`. -/
private lemma sum_range_perm_sub_eq_prefixExcess {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) :
    (∑ d ∈ Finset.range k, (if h : d < m then (((π ⟨d, h⟩).1 : ℝ) - (d : ℝ)) else 0)) =
      (prefixExcess π k : ℝ) := by
  unfold prefixExcess
  rw [← Finset.sum_filter, Int.cast_sum]
  refine Finset.sum_bij (fun d hd => ⟨d, by have := Finset.mem_range.mp hd; omega⟩) ?_ ?_ ?_ ?_
  · intro d hd; simp [Finset.mem_range.mp hd]
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro d hd
    have hlt : d.1 < k := (Finset.mem_filter.mp hd).2
    exact ⟨d.1, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
  · intro d hd
    have hdm : d < m := by have := Finset.mem_range.mp hd; omega
    rw [dif_pos hdm]; push_cast; ring

/-- Generic discrete Abel-summation bound:
`|∑_{r < L} w(r) * (π(r) - r)| ≤ W * F(L) + D * Δ(π)` whenever `|w(r)| ≤ W` and `|w(r) - w(r+1)| ≤ D`. -/
private lemma abel_perm_sum_abs_le {m : ℕ} (π : Equiv.Perm (Fin m)) (L : ℕ) (hL : L ≤ m)
    (w : ℕ → ℝ) (W D : ℝ) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hw_bound : ∀ r < L, |w r| ≤ W)
    (hw_lip : ∀ r, r + 1 < L → |w r - w (r + 1)| ≤ D) :
    |∑ r ∈ Finset.range L, w r * (if h : r < m then (((π ⟨r, h⟩).1 : ℝ) - (r : ℝ)) else 0)| ≤
      W * (prefixExcess π L : ℝ) + D * (quadDisp π : ℝ) := by
  let g : ℕ → ℝ := fun r => if h : r < m then (((π ⟨r, h⟩).1 : ℝ) - (r : ℝ)) else 0
  let S : ℕ → ℝ := fun k => (prefixExcess π k : ℝ)
  have hS0 : S 0 = 0 := by simp [S, prefixExcess_zero]
  have hS_step : ∀ k < L, S (k + 1) - S k = g k := by
    intro k hk
    have h1 := sum_range_perm_sub_eq_prefixExcess π (k + 1) (by omega)
    have h2 := sum_range_perm_sub_eq_prefixExcess π k (by omega)
    dsimp [S, g]
    rw [← h1, ← h2, Finset.sum_range_succ]
    ring
  cases L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero, prefixExcess_zero, Int.cast_zero,
      mul_zero, zero_add]
    exact mul_nonneg hD (by exact_mod_cast quadDisp_nonneg π)
  | succ L' =>
    -- Exact summation by parts: ∑_{r < L'+1} w r * (S (r+1) - S r) = w L' * S (L'+1) + ∑_{r < L'} (w r - w (r+1)) * S (r+1)
    have hpart : (∑ r ∈ Finset.range (L' + 1), w r * g r) =
        w L' * S (L' + 1) + ∑ r ∈ Finset.range L', (w r - w (r + 1)) * S (r + 1) := by
      have hrew : (∑ r ∈ Finset.range (L' + 1), w r * g r) =
          ∑ r ∈ Finset.range (L' + 1), (w r * S (r + 1) - w r * S r) := by
        apply Finset.sum_congr rfl; intro r hr
        rw [← hS_step r (Finset.mem_range.mp hr)]; ring
      rw [hrew, Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ', hS0,
        mul_zero, add_zero]
      have : ∑ r ∈ Finset.range L', (w r - w (r + 1)) * S (r + 1) =
          (∑ r ∈ Finset.range L', w r * S (r + 1)) - ∑ r ∈ Finset.range L', w (r + 1) * S (r + 1) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r _; ring
      linarith
    rw [hpart]
    have hF_nn : ∀ k : ℕ, 0 ≤ S k := fun k => by dsimp [S]; exact_mod_cast prefixExcess_nonneg π k
    have hsum_F_le : ∑ r ∈ Finset.range L', S (r + 1) ≤ (quadDisp π : ℝ) := by
      have hQR : (quadDisp π : ℝ) = ∑ r ∈ Finset.range m, S (r + 1) := by
        dsimp [S]; rw [quadDisp_eq_sum_prefixExcess, Int.cast_sum]
      rw [hQR]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun r _ _ => hF_nn (r + 1))
    calc |w L' * S (L' + 1) + ∑ r ∈ Finset.range L', (w r - w (r + 1)) * S (r + 1)|
        ≤ |w L' * S (L' + 1)| + |∑ r ∈ Finset.range L', (w r - w (r + 1)) * S (r + 1)| :=
          abs_add_le _ _
      _ ≤ W * S (L' + 1) + ∑ r ∈ Finset.range L', |(w r - w (r + 1)) * S (r + 1)| := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg (hF_nn (L' + 1))]
            exact mul_le_mul_of_nonneg_right (hw_bound L' (by omega)) (hF_nn (L' + 1))
          · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ W * S (L' + 1) + ∑ r ∈ Finset.range L', D * S (r + 1) := by
          apply add_le_add le_rfl
          apply Finset.sum_le_sum; intro r hr
          rw [abs_mul, abs_of_nonneg (hF_nn (r + 1))]
          exact mul_le_mul_of_nonneg_right (hw_lip r (by have := Finset.mem_range.mp hr; omega)) (hF_nn (r + 1))
      _ = W * S (L' + 1) + D * ∑ r ∈ Finset.range L', S (r + 1) := by rw [← Finset.mul_sum]
      _ ≤ W * S (L' + 1) + D * (quadDisp π : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_F_le hD)

/-- **Lemma 5.2(ii)**: `ℓ∞` and `ℓ²` bounds on `ε = E · 1`. -/
theorem lemma_5_2_ii {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let Δ : ℝ := (quadDisp π : ℝ)
    let a : ℝ := cbrtR Δ
    let b : ℝ := cbrtR n
    (∀ i, |rowPert d0 π i| ≤ 512 * a ^ 2 / n ^ 2) ∧
    (∀ i, |rowPert d0 π i| ≤ 4608 / b ^ 2) ∧
    (∑ i : Fin (m + 1), (rowPert d0 π i) ^ 2 ≤ 512 ^ 2 * a ^ 5 / n ^ 4) := by
  intro n Δ a b
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hroots := regime2_root_bounds hm π hΔ1 hΔ2
  rcases hroots with ⟨hb_ge, hq_ge, ha_le, ha2_le, hs_le, hF_le⟩
  have hn_pos : 0 < n := by positivity
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℤ) < quadDisp π := by omega
    dsimp [Δ]; exact_mod_cast this
  have ha3 : a ^ 3 = Δ := cbrtR_cube (le_of_lt hΔ_pos)
  have hb3 : b ^ 3 = n := cbrtR_cube (le_of_lt hn_pos)
  have ha_pos : 0 < a := cbrtR_pos hΔ_pos
  have hb_pos : 0 < b := cbrtR_pos hn_pos
  have hd_lt : ∀ i, d0 i < 8 / n := d_lt_eight_div_n hm1 1 hd0
  have hd_lip : ∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1),
      |d0 ⟨k.1 + 1, hk⟩ - d0 k| < 128 / n ^ 2 := d0_lipschitz hm1 hd0
  -- Pointwise Abel bound: |ε_i| ≤ (64 / n^2) * (F(m - i) + F(i)) + (2048 / n^3) * Δ
  have hpt_eps : ∀ i : Fin (m + 1),
      |rowPert d0 π i| ≤
        (64 / n ^ 2) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) +
        (2048 / n ^ 3) * Δ := by
    intro i
    -- Split rowPert d0 π i = d0 i * (S_right + S_left)
    let wR : ℕ → ℝ := fun r => if h : i.1 + r + 1 < m + 1 then d0 ⟨i.1 + r + 1, h⟩ else 0
    let wL : ℕ → ℝ := fun r => if h : r + 1 ≤ i.1 then d0 ⟨i.1 - (r + 1), by omega⟩ else 0
    let g : ℕ → ℝ := fun r => if h : r < m then (((π ⟨r, h⟩).1 : ℝ) - (r : ℝ)) else 0
    have hsplit_row : rowPert d0 π i =
        d0 i * ((∑ r ∈ Finset.range (m - i.1), wR r * g r) +
                (∑ r ∈ Finset.range i.1, wL r * g r)) := by
      unfold rowPert
      have hfactor : (∑ j : Fin (m + 1), pertE d0 π i j) =
          d0 i * ∑ j : Fin (m + 1), d0 j * (toeplitzMatrix π i j - T0 m i j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [pertE]; ring
      rw [hfactor]; congr 1
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1))
          (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hfilter_eq : (∑ j : Fin (m + 1), d0 j * (toeplitzMatrix π i j - T0 m i j)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1),
            d0 j * (toeplitzMatrix π i j - T0 m i j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1),
            d0 j * (toeplitzMatrix π i j - T0 m i j)) := by
        rw [← Finset.sum_union hdisj]
        have hunion : (Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1)) ∪
            (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1)) = Finset.univ.erase i := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact ⟨fun heq => by subst heq; omega, trivial⟩
            · exact ⟨fun heq => by subst heq; omega, trivial⟩
          · rintro ⟨hne, _⟩; have : j.1 ≠ i.1 := fun h => hne (Fin.ext h); omega
        rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), toeplitz_sub_T0_apply,
          dif_pos rfl, mul_zero, zero_add]
      rw [hfilter_eq]; congr 1
      · refine Finset.sum_bij (fun j hj => j.1 - i.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj; have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]; have := j.2; omega
        · intro a ha b hb h
          have ha' : i.1 < a.1 := (Finset.mem_filter.mp ha).2
          have hb' : i.1 < b.1 := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨⟨i.1 + r + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 < i.1 + r + 1; omega⟩,
            by dsimp; omega⟩
        · intro j hj
          have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => by subst h; omega
          have hidx_eq : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
          have hrm : j.1 - i.1 - 1 < m := by have := j.2; omega
          rw [toeplitz_sub_T0_apply, dif_neg hne]
          dsimp [wR, g]
          rw [dif_pos (by omega), dif_pos hrm]
          have hj_eq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext hidx_eq
          have hd_eq : distIdx hne = ⟨j.1 - i.1 - 1, hrm⟩ := by
            apply Fin.ext; dsimp [distIdx, natDist]; omega
          rw [hj_eq, hd_eq]
      · refine Finset.sum_bij (fun j hj => i.1 - j.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj; have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]; omega
        · intro a ha b hb h
          have ha' : a.1 < i.1 := (Finset.mem_filter.mp ha).2
          have hb' : b.1 < i.1 := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨⟨i.1 - (r + 1), by have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 - (r + 1) < i.1; omega⟩,
            by dsimp; omega⟩
        · intro j hj
          have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => by subst h; omega
          have hrm : i.1 - j.1 - 1 < m := by have := i.2; omega
          rw [toeplitz_sub_T0_apply, dif_neg hne]
          dsimp [wL, g]
          rw [dif_pos (by omega), dif_pos hrm]
          have hj_eq : (⟨i.1 - (i.1 - j.1 - 1 + 1), by have := i.2; omega⟩ : Fin (m + 1)) = j :=
            Fin.ext (by dsimp; omega)
          have hd_eq : distIdx hne = ⟨i.1 - j.1 - 1, hrm⟩ := by
            apply Fin.ext; dsimp [distIdx, natDist]; omega
          rw [hj_eq, hd_eq]
    have hR_bound := abel_perm_sum_abs_le π (m - i.1) (by omega) wR (8 / n) (128 / n ^ 2)
      (by positivity) (by positivity)
      (fun r hr => by
        dsimp [wR]; rw [dif_pos (by omega)]
        rw [abs_of_pos (hd0.1 _)]; exact le_of_lt (hd_lt _))
      (fun r hr => by
        dsimp [wR]; rw [dif_pos (by omega), dif_pos (by omega)]
        have h1 := hd_lip ⟨i.1 + r + 1, by omega⟩ (by dsimp; omega)
        rw [abs_sub_comm] at h1
        exact le_of_lt h1)
    have hL_bound := abel_perm_sum_abs_le π i.1 (by have := i.2; omega) wL (8 / n) (128 / n ^ 2)
      (by positivity) (by positivity)
      (fun r hr => by
        dsimp [wL]; rw [dif_pos (by omega)]
        rw [abs_of_pos (hd0.1 _)]; exact le_of_lt (hd_lt _))
      (fun r hr => by
        dsimp [wL]; rw [dif_pos (by omega), dif_pos (by omega)]
        have h1 := hd_lip ⟨i.1 - (r + 2), by have := i.2; omega⟩ (by have := i.2; dsimp; omega)
        have hidx : (⟨i.1 - (r + 2) + 1, by have := i.2; omega⟩ : Fin (m + 1)) =
            ⟨i.1 - (r + 1), by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact le_of_lt h1)
    rw [hsplit_row, abs_mul, abs_of_pos (hd0.1 i)]
    have hsum_abs : |(∑ r ∈ Finset.range (m - i.1), wR r * g r) +
        (∑ r ∈ Finset.range i.1, wL r * g r)| ≤
        (8 / n) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) +
        (256 / n ^ 2) * Δ := by
      calc |(∑ r ∈ Finset.range (m - i.1), wR r * g r) + (∑ r ∈ Finset.range i.1, wL r * g r)|
          ≤ |∑ r ∈ Finset.range (m - i.1), wR r * g r| + |∑ r ∈ Finset.range i.1, wL r * g r| :=
            abs_add_le _ _
        _ ≤ ((8 / n) * (prefixExcess π (m - i.1) : ℝ) + (128 / n ^ 2) * Δ) +
            ((8 / n) * (prefixExcess π i.1 : ℝ) + (128 / n ^ 2) * Δ) := add_le_add hR_bound hL_bound
        _ = (8 / n) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) + (256 / n ^ 2) * Δ := by ring
    calc d0 i * |(∑ r ∈ Finset.range (m - i.1), wR r * g r) + (∑ r ∈ Finset.range i.1, wL r * g r)|
        ≤ (8 / n) * ((8 / n) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) +
            (256 / n ^ 2) * Δ) :=
          mul_le_mul (le_of_lt (hd_lt i)) hsum_abs (abs_nonneg _) (by positivity)
      _ = (64 / n ^ 2) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) +
          (2048 / n ^ 3) * Δ := by ring
  -- Deduce ℓ∞ bound: |ε_i| ≤ 512 * a^2 / n^2
  have hinf : ∀ i, |rowPert d0 π i| ≤ 512 * a ^ 2 / n ^ 2 := by
    intro i
    have hΔ_div : Δ / n ≤ 3 * a ^ 2 / b := by
      rw [div_le_div_iff₀ hn_pos hb_pos, ← ha3, ← hb3]
      have hab : a * b ≤ 3 * b ^ 3 := by
        have := mul_le_mul_of_nonneg_right ha_le (le_of_lt hb_pos)
        linarith [show (3 * b ^ 2) * b = 3 * b ^ 3 by ring]
      calc a ^ 3 * b = a ^ 2 * (a * b) := by ring
        _ ≤ a ^ 2 * (3 * b ^ 3) := mul_le_mul_of_nonneg_left hab (sq_nonneg a)
        _ = 3 * a ^ 2 * b ^ 3 := by ring
    have h6144 : 2048 * (3 / b) ≤ 128 := by
      have : 2048 * (3 / b) = 6144 / b := by ring
      rw [this, div_le_iff₀ hb_pos]; linarith
    calc |rowPert d0 π i|
        ≤ (64 / n ^ 2) * ((prefixExcess π (m - i.1) : ℝ) + (prefixExcess π i.1 : ℝ)) +
            (2048 / n ^ 3) * Δ := hpt_eps i
      _ ≤ (64 / n ^ 2) * (3 * a ^ 2 + 3 * a ^ 2) + (2048 / n ^ 2) * (Δ / n) := by
          have h1 : (2048 / n ^ 3) * Δ = (2048 / n ^ 2) * (Δ / n) := by ring
          rw [h1]
          exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hF_le _) (hF_le _)) (by positivity)) le_rfl
      _ ≤ (384 * a ^ 2 / n ^ 2) + (2048 / n ^ 2) * (3 * a ^ 2 / b) := by
          have h1 : (64 / n ^ 2) * (3 * a ^ 2 + 3 * a ^ 2) = 384 * a ^ 2 / n ^ 2 := by ring
          rw [h1]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ_div (by positivity))
      _ = (384 + 2048 * (3 / b)) * (a ^ 2 / n ^ 2) := by ring
      _ ≤ 512 * (a ^ 2 / n ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 512 * a ^ 2 / n ^ 2 := by ring
  have hinf_b : ∀ i, |rowPert d0 π i| ≤ 4608 / b ^ 2 := by
    intro i
    calc |rowPert d0 π i| ≤ 512 * a ^ 2 / n ^ 2 := hinf i
      _ ≤ 512 * (3 * b ^ 2) ^ 2 / n ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg n)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt ha_pos) ha_le 2) (by norm_num)
      _ = 4608 / b ^ 2 := by
          rw [← hb3]; field_simp [ne_of_gt hb_pos]; ring
  -- Deduce ℓ² bound: ∑ ε_i^2 ≤ 512^2 * a^5 / n^4
  have hl2 : ∑ i : Fin (m + 1), (rowPert d0 π i) ^ 2 ≤ 512 ^ 2 * a ^ 5 / n ^ 4 := by
    have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
      have hid : 3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 =
          (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by ring
      linarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hpt2 : ∀ i : Fin (m + 1), (rowPert d0 π i) ^ 2 ≤
        3 * ((64 / n ^ 2) ^ 2 * (prefixExcess π (m - i.1) : ℝ) ^ 2 +
             (64 / n ^ 2) ^ 2 * (prefixExcess π i.1 : ℝ) ^ 2 +
             (2048 / n ^ 3) ^ 2 * Δ ^ 2) := by
      intro i
      have h1 := hpt_eps i
      have h2 : (rowPert d0 π i) ^ 2 ≤
          ((64 / n ^ 2) * (prefixExcess π (m - i.1) : ℝ) +
           (64 / n ^ 2) * (prefixExcess π i.1 : ℝ) +
           (2048 / n ^ 3) * Δ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h3 := hsq3 ((64 / n ^ 2) * (prefixExcess π (m - i.1) : ℝ))
        ((64 / n ^ 2) * (prefixExcess π i.1 : ℝ)) ((2048 / n ^ 3) * Δ)
      linarith [show ((64 / n ^ 2) * (prefixExcess π (m - i.1) : ℝ)) ^ 2 =
          (64 / n ^ 2) ^ 2 * (prefixExcess π (m - i.1) : ℝ) ^ 2 by ring,
        show ((64 / n ^ 2) * (prefixExcess π i.1 : ℝ)) ^ 2 =
          (64 / n ^ 2) ^ 2 * (prefixExcess π i.1 : ℝ) ^ 2 by ring,
        show ((2048 / n ^ 3) * Δ) ^ 2 = (2048 / n ^ 3) ^ 2 * Δ ^ 2 by ring]
    have hsum_F2 : ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) ^ 2 ≤ 3 * a ^ 5 := by
      have hsum_F : ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) = Δ := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, prefixExcess_zero, Int.cast_zero, zero_add, Fin.val_succ]
        rw [Fin.sum_univ_eq_sum_range (fun k => (prefixExcess π (k + 1) : ℝ)) m]
        dsimp [Δ]; rw [quadDisp_eq_sum_prefixExcess, Int.cast_sum]
      calc ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) ^ 2
          ≤ ∑ i : Fin (m + 1), (3 * a ^ 2) * (prefixExcess π i.1 : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            have hnn : 0 ≤ (prefixExcess π i.1 : ℝ) := by exact_mod_cast prefixExcess_nonneg π i.1
            rw [sq]; exact mul_le_mul_of_nonneg_right (hF_le i.1) hnn
        _ = (3 * a ^ 2) * ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = 3 * a ^ 2 * Δ := by rw [hsum_F]
        _ = 3 * a ^ 5 := by rw [← ha3]; ring
    have hsum_F2_rev : ∑ i : Fin (m + 1), (prefixExcess π (m - i.1) : ℝ) ^ 2 ≤ 3 * a ^ 5 := by
      have heq : ∑ i : Fin (m + 1), (prefixExcess π (m - i.1) : ℝ) ^ 2 =
          ∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) ^ 2 :=
        Fintype.sum_equiv (revEquiv (m + 1)) _ _ (fun i => by
          have hval : (revEquiv (m + 1) i).1 = m - i.1 := by
            change (Fin.rev i).1 = m - i.1; rw [Fin.val_rev]; have := i.2; omega
          rw [hval])
      rw [heq]; exact hsum_F2
    have hsum_le : ∑ i : Fin (m + 1), (rowPert d0 π i) ^ 2 ≤
        73728 * a ^ 5 / n ^ 4 + 12582912 * Δ ^ 2 / n ^ 5 := by
      calc ∑ i : Fin (m + 1), (rowPert d0 π i) ^ 2
          ≤ ∑ i : Fin (m + 1),
              3 * ((64 / n ^ 2) ^ 2 * (prefixExcess π (m - i.1) : ℝ) ^ 2 +
                   (64 / n ^ 2) ^ 2 * (prefixExcess π i.1 : ℝ) ^ 2 +
                   (2048 / n ^ 3) ^ 2 * Δ ^ 2) :=
            Finset.sum_le_sum (fun i _ => hpt2 i)
        _ = 3 * (64 / n ^ 2) ^ 2 * (∑ i : Fin (m + 1), (prefixExcess π (m - i.1) : ℝ) ^ 2) +
            3 * (64 / n ^ 2) ^ 2 * (∑ i : Fin (m + 1), (prefixExcess π i.1 : ℝ) ^ 2) +
            3 * n * (2048 / n ^ 3) ^ 2 * Δ ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [n]; ring
        _ ≤ 3 * (64 / n ^ 2) ^ 2 * (3 * a ^ 5) + 3 * (64 / n ^ 2) ^ 2 * (3 * a ^ 5) +
            3 * n * (2048 / n ^ 3) ^ 2 * Δ ^ 2 := by
            apply add_le_add _ le_rfl
            exact add_le_add
              (mul_le_mul_of_nonneg_left hsum_F2_rev (by positivity))
              (mul_le_mul_of_nonneg_left hsum_F2 (by positivity))
        _ = 73728 * a ^ 5 / n ^ 4 + 12582912 * Δ ^ 2 / n ^ 5 := by
            field_simp [ne_of_gt hn_pos]; ring
    have hterm2 : 12582912 * Δ ^ 2 / n ^ 5 ≤ 188416 * a ^ 5 / n ^ 4 := by
      have hΔ2_eq : Δ ^ 2 = a ^ 5 * a := by rw [← ha3]; ring
      rw [hΔ2_eq]
      have hdiv : a / n ≤ 3 / b := by
        rw [div_le_div_iff₀ hn_pos hb_pos, ← hb3]
        have := mul_le_mul_of_nonneg_right ha_le (le_of_lt hb_pos)
        linarith [show (3 * b ^ 2) * b = 3 * b ^ 3 by ring]
      have hsmall : 12582912 * (3 / b) ≤ 188416 := by
        have : 12582912 * (3 / b) = 37748736 / b := by ring
        rw [this, div_le_iff₀ hb_pos]; linarith
      calc 12582912 * (a ^ 5 * a) / n ^ 5
          = (12582912 * (a / n)) * (a ^ 5 / n ^ 4) := by ring
        _ ≤ (12582912 * (3 / b)) * (a ^ 5 / n ^ 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity)
        _ ≤ 188416 * (a ^ 5 / n ^ 4) :=
            mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = 188416 * a ^ 5 / n ^ 4 := by ring
    have hcomb : 73728 * a ^ 5 / n ^ 4 + 188416 * a ^ 5 / n ^ 4 = 512 ^ 2 * a ^ 5 / n ^ 4 := by ring
    linarith
  exact ⟨hinf, hinf_b, hl2⟩

/-! ### 3. Lemma 5.2(iii): `ℓ∞` and `ℓ²` Bounds on `v_i = log(d_i / d₀_i)` -/

/-- Spectral lower bound on `I + P₀`: for every vector `v : Fin (m + 1) → ℝ`,
`(3 / 128) ^ 2 * ∑ i, (v i)^2 ≤ ∑ i, (v i + ∑ j, P₀ i j * v j)^2`. -/
lemma norm_add_P0_mulVec_ge {m : ℕ} (hm : 3 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) (v : Fin (m + 1) → ℝ) :
    (3 / 128 : ℝ) ^ 2 * ∑ i : Fin (m + 1), v i ^ 2 ≤
      ∑ i : Fin (m + 1), (v i + ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j * v j) ^ 2 := by
  let P0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := scaledMatrix (T0 m) d0
  have hP0_symm : ∀ i j, P0 i j = P0 j i := fun i j => by
    dsimp [P0, scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
  have hP0_herm : P0.IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hP0_symm j i]
  have hP0_col : ∀ j, ∑ i : Fin (m + 1), P0 i j = 1 := fun j => by
    have h1 : ∀ i, P0 i j = P0 j i := fun i => hP0_symm i j
    simp_rw [h1]; dsimp [P0, scaledMatrix]
    have h := hd0.2 j; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  have hdob : ∀ j k : Fin (m + 1), colTV P0 j k ≤ 125 / 128 := dobrushin_P0_le hm hd0
  let uBasis := hP0_herm.eigenvectorBasis
  let lam : Fin (m + 1) → ℝ := hP0_herm.eigenvalues
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i k => (uBasis k : Fin (m + 1) → ℝ) i
  have hU_orth : ∀ a b : Fin (m + 1), ∑ i : Fin (m + 1), U i a * U i b = if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp uBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [U, dotProduct, mul_comm] using h
  have hU_orth_row : ∀ i j : Fin (m + 1), ∑ k : Fin (m + 1), U i k * U j k = if i = j then 1 else 0 := by
    have h1 : (hP0_herm.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        star (hP0_herm.eigenvectorUnitary : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 :=
      Unitary.coe_mul_star_self hP0_herm.eigenvectorUnitary
    intro i j
    have hij := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M i j) h1
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using hij
  have hmulVec_u : ∀ k i : Fin (m + 1), ∑ j : Fin (m + 1), P0 i j * U j k = lam k * U i k := by
    intro k i
    have h := congrFun (hP0_herm.mulVec_eigenvectorBasis k) i
    simpa [U, lam, Matrix.mulVec, dotProduct] using h
  -- Every eigenvalue satisfies 3/128 ≤ 1 + lam k (either lam k = 1, or u_k ⊥ 1 so |lam k| ≤ 125/128)
  have h1_add_lam : ∀ k : Fin (m + 1), (3 / 128 : ℝ) ≤ 1 + lam k := by
    intro k
    by_cases h1 : lam k = 1
    · rw [h1]; norm_num
    · have hsum0 : ∑ i : Fin (m + 1), U i k = 0 := by
        have heq : lam k * ∑ i, U i k = ∑ i, U i k := by
          calc lam k * ∑ i, U i k = ∑ i, lam k * U i k := Finset.mul_sum _ _ _
            _ = ∑ i, ∑ j, P0 i j * U j k := Finset.sum_congr rfl (fun i _ => (hmulVec_u k i).symm)
            _ = ∑ j, (∑ i, P0 i j) * U j k := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
            _ = ∑ j, U j k := by simp_rw [hP0_col, one_mul]
        have h2 : (lam k - 1) * ∑ i, U i k = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)
      have hne : ∃ i, U i k ≠ 0 := by
        by_contra hall; push Not at hall; have := hU_orth k k; simp [hall] at this
      have hle := eigval_abs_le_dobrushin hdob hne hsum0 (hmulVec_u k)
      linarith [neg_abs_le (lam k)]
  -- Parseval for any vector w: ∑_i w_i^2 = ∑_k (∑_i w_i U_{i,k})^2
  have hparseval : ∀ w : Fin (m + 1) → ℝ,
      ∑ i : Fin (m + 1), w i ^ 2 = ∑ k : Fin (m + 1), (∑ i : Fin (m + 1), w i * U i k) ^ 2 := by
    intro w
    calc ∑ i : Fin (m + 1), w i ^ 2
        = ∑ i, ∑ j, (w i * w j) * (if i = j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ i) h
      _ = ∑ i, ∑ j, (w i * w j) * ∑ k, U i k * U j k := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [hU_orth_row i j]
      _ = ∑ k, ∑ i, ∑ j, (w i * U i k) * (w j * U j k) := by
          have h1 : ∀ i j, (w i * w j) * ∑ k, U i k * U j k = ∑ k, (w i * U i k) * (w j * U j k) := by
            intro i j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
          simp_rw [h1]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ k, (∑ i, w i * U i k) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  let w : Fin (m + 1) → ℝ := fun i => v i + ∑ j, P0 i j * v j
  have hinner_w : ∀ k : Fin (m + 1), ∑ i, w i * U i k = (1 + lam k) * ∑ j, v j * U j k := by
    intro k
    have h1 : ∀ i, w i * U i k = v i * U i k + ∑ j, v j * (P0 j i * U i k) := by
      intro i; dsimp [w]; rw [add_mul, Finset.sum_mul]; congr 1
      apply Finset.sum_congr rfl; intro j _; rw [hP0_symm i j]; ring
    simp_rw [h1, Finset.sum_add_distrib]
    have h2 : ∑ i, ∑ j, v j * (P0 j i * U i k) = lam k * ∑ j, v j * U j k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum, hmulVec_u k j]; ring
    rw [h2]; ring
  rw [hparseval v, hparseval w, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  rw [hinner_w k, mul_pow]
  have hsq : (3 / 128 : ℝ) ^ 2 ≤ (1 + lam k) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (h1_add_lam k) 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Elementary bound `|exp t - 1 - t| ≤ t^2` for `|t| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_sub_le_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1 - t| ≤ t ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  exact le_trans h1 (by nlinarith [sq_nonneg t])

/-- Elementary bound `|exp t - 1| ≤ 2 * |t|` for `|t| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_le_two_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have h := abs_exp_sub_one_sub_le_sq ht
  have htri : |Real.exp t - 1| ≤ |Real.exp t - 1 - t| + |t| := by
    have : Real.exp t - 1 = (Real.exp t - 1 - t) + t := by ring
    conv_lhs => rw [this]
    exact abs_add_le (Real.exp t - 1 - t) t
  have hsq : t ^ 2 ≤ |t| := by
    rw [← sq_abs, sq]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : |t| ≤ 1) (abs_nonneg t)
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 5.2(iii)**: `ℓ∞` and `ℓ²` bounds on `v_i = log(d_i / d₀_i)`. -/
theorem lemma_5_2_iii {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 d : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let Δ : ℝ := (quadDisp π : ℝ)
    let a : ℝ := cbrtR Δ
    let b : ℝ := cbrtR n
    (∀ i, |logRatio d0 d i| ≤ 2 ^ 17 * a ^ 2 / n ^ 2) ∧
    (∀ i, |logRatio d0 d i| ≤ 1 / 2 ^ 20) ∧
    (∑ i : Fin (m + 1), (logRatio d0 d i) ^ 2 ≤ (2 ^ 15) ^ 2 * a ^ 5 / n ^ 4) := by
  intro n Δ a b
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hm3 : 3 ≤ m := by unfold N0_threshold at hm; omega
  have hroots := regime2_root_bounds hm π hΔ1 hΔ2
  rcases hroots with ⟨hb_ge, hq_ge, ha_le, ha2_le, hs_le, hF_le⟩
  have hn_pos : 0 < n := by positivity
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℤ) < quadDisp π := by omega
    dsimp [Δ]; exact_mod_cast this
  have ha3 : a ^ 3 = Δ := cbrtR_cube (le_of_lt hΔ_pos)
  have hb3 : b ^ 3 = n := cbrtR_cube (le_of_lt hn_pos)
  have hq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hb_pos : 0 < b := cbrtR_pos hn_pos
  have hb2_ge : (2 ^ 44 : ℝ) ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ 22) hb_ge 2
    linarith [show ((2 ^ 22 : ℝ) ^ 2) = 2 ^ 44 by norm_num]
  have h52i := lemma_5_2_i hm1 π hd0
  rcases h52i with ⟨hE_inf, hE_col2, hE_frob, hE_col1⟩
  have h52ii := lemma_5_2_ii hm π hΔ1 hΔ2 hd0
  rcases h52ii with ⟨heps_inf, heps_b, heps_l2⟩
  -- Define r_i = d_i / d0_i, P_tilde = D0 T(pi) D0 = P0 + E > 0, row sums s_i = 1 + ε_i
  let r : Fin (m + 1) → ℝ := fun i => d i / d0 i
  let Pt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := scaledMatrix (toeplitzMatrix π) d0
  let srow : Fin (m + 1) → ℝ := fun i => 1 + rowPert d0 π i
  let η : ℝ := 512 * a ^ 2 / n ^ 2
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ 1 / 1024 := by
    have h1 : η ≤ 4608 / b ^ 2 := by
      have hsq : a ^ 2 ≤ (3 * b ^ 2) ^ 2 := pow_le_pow_left₀ (cbrtR_nonneg (le_of_lt hΔ_pos)) ha_le 2
      calc η = 512 * a ^ 2 / n ^ 2 := rfl
        _ ≤ 512 * (3 * b ^ 2) ^ 2 / n ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg n)
        _ = 4608 / b ^ 2 := by rw [← hb3]; field_simp [ne_of_gt hb_pos]; ring
    have h2 : 4608 / b ^ 2 ≤ 1 / 1024 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (by norm_num)]; linarith
    exact le_trans h1 h2
  have hPt_eq : ∀ i j, Pt i j = scaledMatrix (T0 m) d0 i j + pertE d0 π i j := fun i j => by
    dsimp [Pt, scaledMatrix, pertE]; ring
  have hPt_pos : ∀ i j, 0 < Pt i j := fun i j =>
    mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos π i j)) (hd0.1 j)
  have hPt_row : ∀ i, ∑ j : Fin (m + 1), Pt i j = srow i := fun i => by
    simp_rw [hPt_eq, Finset.sum_add_distrib]
    have hP0_row : ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
      dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
    rw [hP0_row]; rfl
  have hsrow_lo : ∀ i, 1 - η ≤ srow i := fun i => by
    dsimp [srow]; linarith [neg_abs_le (rowPert d0 π i), heps_inf i]
  have hsrow_hi : ∀ i, srow i ≤ 1 + η := fun i => by
    dsimp [srow]; linarith [le_abs_self (rowPert d0 π i), heps_inf i]
  have hsrow_pos : ∀ i, 0 < srow i := fun i => by linarith [hsrow_lo i]
  -- Fixed-point equation: 1 / r i = ∑ j, Pt i j * r j
  have hfp : ∀ i : Fin (m + 1), (r i)⁻¹ = ∑ j : Fin (m + 1), Pt i j * r j := by
    intro i
    have h1 := hd.2 i
    have h2 : d i * ∑ j : Fin (m + 1), toeplitzMatrix π i j * d j =
        r i * ∑ j : Fin (m + 1), Pt i j * r j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      dsimp [r, Pt, scaledMatrix]
      field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 j)]
    rw [h2] at h1
    have hr_pos : 0 < r i := div_pos (hd.1 i) (hd0.1 i)
    field_simp [ne_of_gt hr_pos] at h1 ⊢
    linarith
  -- Step 1: ℓ∞ bound via Birkhoff projective contraction on row-stochastic Phat_{i,j} = Pt_{i,j} / srow i
  let Phat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j => Pt i j / srow i
  have hPhat_nn : ∀ i j, 0 ≤ Phat i j := fun i j => div_nonneg (le_of_lt (hPt_pos i j)) (le_of_lt (hsrow_pos i))
  have hPhat_row : ∀ i, ∑ j : Fin (m + 1), Phat i j = 1 := fun i => by
    dsimp [Phat]; rw [← Finset.sum_div, hPt_row i, div_self (ne_of_gt (hsrow_pos i))]
  -- Row TV distance of Phat ≤ 251 / 256
  have hPhat_tv : ∀ i₀ i₁ : Fin (m + 1),
      (1 / 2 : ℝ) * ∑ j : Fin (m + 1), |Phat i₀ j - Phat i₁ j| ≤ 251 / 256 := by
    intro i₀ i₁
    have hdiff_i : ∀ i : Fin (m + 1),
        ∑ j : Fin (m + 1), |Phat i j - scaledMatrix (T0 m) d0 i j| ≤
          (256 / Real.sqrt n + η) / (1 - η) := by
      intro i
      have hpt : ∀ j : Fin (m + 1), |Phat i j - scaledMatrix (T0 m) d0 i j| ≤
          |pertE d0 π i j| / srow i + scaledMatrix (T0 m) d0 i j * |1 - srow i| / srow i := by
        intro j
        have heq : Phat i j - scaledMatrix (T0 m) d0 i j =
            pertE d0 π i j / srow i + scaledMatrix (T0 m) d0 i j * (1 - srow i) / srow i := by
          dsimp [Phat]; rw [hPt_eq]; field_simp [ne_of_gt (hsrow_pos i)]; ring
        rw [heq]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos (hsrow_pos i)]
        · have hP0_pos_ij : 0 < scaledMatrix (T0 m) d0 i j :=
            mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos 1 i j)) (hd0.1 j)
          rw [abs_div, abs_mul, abs_of_pos (hsrow_pos i), abs_of_pos hP0_pos_ij]
      have hP0_row : ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
        dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      have hE_row1 : ∑ j : Fin (m + 1), |pertE d0 π i j| ≤ 256 / Real.sqrt n := by
        have hsym : ∀ j, |pertE d0 π i j| = |pertE d0 π j i| := fun j => by rw [pertE_symm]
        simp_rw [hsym]
        calc ∑ j : Fin (m + 1), |pertE d0 π j i|
            ≤ 64 * Real.sqrt (quadDisp π : ℝ) / (n * Real.sqrt n) := hE_col1 i
          _ ≤ 64 * (4 * n) / (n * Real.sqrt n) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (by positivity)
          _ = 256 / Real.sqrt n := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
      have h1s : |1 - srow i| ≤ η := by
        dsimp [srow]; rw [show 1 - (1 + rowPert d0 π i) = -rowPert d0 π i by ring, abs_neg]
        exact heps_inf i
      calc ∑ j : Fin (m + 1), |Phat i j - scaledMatrix (T0 m) d0 i j|
          ≤ ∑ j : Fin (m + 1), (|pertE d0 π i j| / srow i +
              scaledMatrix (T0 m) d0 i j * |1 - srow i| / srow i) :=
            Finset.sum_le_sum (fun j _ => hpt j)
        _ = (∑ j, |pertE d0 π i j|) / srow i + (∑ j, scaledMatrix (T0 m) d0 i j) * |1 - srow i| / srow i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
        _ = ((∑ j, |pertE d0 π i j|) + |1 - srow i|) / srow i := by rw [hP0_row, one_mul, add_div]
        _ ≤ (256 / Real.sqrt n + η) / (1 - η) := by
            apply div_le_div₀ (by positivity) (add_le_add hE_row1 h1s) (by linarith) (hsrow_lo i)
    have hP0_tv : (1 / 2 : ℝ) * ∑ j : Fin (m + 1),
        |scaledMatrix (T0 m) d0 i₀ j - scaledMatrix (T0 m) d0 i₁ j| ≤ 125 / 128 := by
      have h := dobrushin_P0_le hm3 hd0 i₀ i₁
      unfold colTV at h
      have hsym : ∀ j, scaledMatrix (T0 m) d0 i₀ j - scaledMatrix (T0 m) d0 i₁ j =
          scaledMatrix (T0 m) d0 j i₀ - scaledMatrix (T0 m) d0 j i₁ := fun j => by
        dsimp [scaledMatrix, T0]; rw [toeplitzMatrix_symm 1 i₀ j, toeplitzMatrix_symm 1 i₁ j]; ring
      simpa only [hsym] using h
    have htri : ∑ j : Fin (m + 1), |Phat i₀ j - Phat i₁ j| ≤
        ∑ j, |Phat i₀ j - scaledMatrix (T0 m) d0 i₀ j| +
        ∑ j, |scaledMatrix (T0 m) d0 i₀ j - scaledMatrix (T0 m) d0 i₁ j| +
        ∑ j, |Phat i₁ j - scaledMatrix (T0 m) d0 i₁ j| := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      have h1 : Phat i₀ j - Phat i₁ j =
          (Phat i₀ j - scaledMatrix (T0 m) d0 i₀ j) +
          (scaledMatrix (T0 m) d0 i₀ j - scaledMatrix (T0 m) d0 i₁ j) +
          (scaledMatrix (T0 m) d0 i₁ j - Phat i₁ j) := by ring
      rw [h1, abs_sub_comm (Phat i₁ j)]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hsmall : (256 / Real.sqrt n + η) / (1 - η) ≤ 1 / 256 := by
      have hq_inv : 256 / Real.sqrt n ≤ 1 / 1024 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hdiff_i i₀, hdiff_i i₁]
  -- Attain r_max and r_min on nonempty Fin (m + 1)
  have hne_univ : (Finset.univ : Finset (Fin (m + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ r hne_univ
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ r hne_univ
  set rmax := r i₁
  set rmin := r i₀
  have hrmin_pos : 0 < rmin := div_pos (hd.1 i₀) (hd0.1 i₀)
  have hrmax_pos : 0 < rmax := div_pos (hd.1 i₁) (hd0.1 i₁)
  have hrmin_le_rmax : rmin ≤ rmax := hi₁_max i₀ (Finset.mem_univ _)
  -- Product bounds: 1 / (1 + η) ≤ rmin * rmax ≤ 1 / (1 - η)
  have hprod_lo : (1 + η)⁻¹ ≤ rmin * rmax := by
    have h1 := hfp i₀
    have hle : ∑ j : Fin (m + 1), Pt i₀ j * r j ≤ srow i₀ * rmax := by
      rw [← hPt_row i₀, Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi₁_max j (Finset.mem_univ _)) (le_of_lt (hPt_pos i₀ j)))
    have h2 : 1 ≤ rmin * (srow i₀ * rmax) := by
      have := mul_le_mul_of_nonneg_left (h1 ▸ hle) (le_of_lt hrmin_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hrmin_pos)] at this
    have h3 : rmin * (srow i₀ * rmax) ≤ (1 + η) * (rmin * rmax) := by
      have := mul_le_mul_of_nonneg_right (hsrow_hi i₀) (mul_nonneg (le_of_lt hrmin_pos) (le_of_lt hrmax_pos))
      linarith
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hprod_hi : rmin * rmax ≤ (1 - η)⁻¹ := by
    have h1 := hfp i₁
    have hge : srow i₁ * rmin ≤ ∑ j : Fin (m + 1), Pt i₁ j * r j := by
      rw [← hPt_row i₁, Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi₀_min j (Finset.mem_univ _)) (le_of_lt (hPt_pos i₁ j)))
    have h2 : rmax * (srow i₁ * rmin) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (h1 ▸ hge) (le_of_lt hrmax_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hrmax_pos)] at this
    have h3 : (1 - η) * (rmin * rmax) ≤ rmax * (srow i₁ * rmin) := by
      have := mul_le_mul_of_nonneg_right (hsrow_lo i₁) (mul_nonneg (le_of_lt hrmin_pos) (le_of_lt hrmax_pos))
      linarith
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith
  -- Birkhoff contraction for Λ := rmax / rmin
  set Λ := rmax / rmin
  have hΛ_ge1 : 1 ≤ Λ := (one_le_div hrmin_pos).mpr hrmin_le_rmax
  have hΛ_bound : Λ - 1 ≤ 350 * η := by
    have hratio : Λ = (srow i₀ / srow i₁) *
        ((∑ j, Phat i₀ j * r j) / (∑ j, Phat i₁ j * r j)) := by
      have h0 : (rmin)⁻¹ = srow i₀ * ∑ j, Phat i₀ j * r j := by
        rw [hfp i₀, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        dsimp [Phat]; field_simp [ne_of_gt (hsrow_pos i₀)]
      have h1 : (rmax)⁻¹ = srow i₁ * ∑ j, Phat i₁ j * r j := by
        rw [hfp i₁, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        dsimp [Phat]; field_simp [ne_of_gt (hsrow_pos i₁)]
      have hden_pos : 0 < ∑ j, Phat i₁ j * r j :=
        Finset.sum_pos (fun j _ => mul_pos (div_pos (hPt_pos i₁ j) (hsrow_pos i₁)) (div_pos (hd.1 j) (hd0.1 j))) hne_univ
      dsimp [Λ]
      have hinv : rmax / rmin = rmin⁻¹ / rmax⁻¹ := by field_simp [ne_of_gt hrmin_pos, ne_of_gt hrmax_pos]
      rw [hinv, h0, h1]; field_simp [ne_of_gt (hsrow_pos i₀), ne_of_gt (hsrow_pos i₁), ne_of_gt hden_pos]
    have hbirk := birkhoff_projective_contraction (Phat i₀) (Phat i₁) r
      (hPhat_nn i₀) (hPhat_nn i₁) (hPhat_row i₀) (hPhat_row i₁)
      hrmin_pos hΛ_ge1 (fun j => hi₀_min j (Finset.mem_univ _))
      (fun j => by
        have h := hi₁_max j (Finset.mem_univ _)
        have heq : Λ * rmin = rmax := div_mul_cancel₀ rmax (ne_of_gt hrmin_pos)
        linarith)
    have htv := hPhat_tv i₀ i₁
    have hinner : (∑ j, Phat i₀ j * r j) / (∑ j, Phat i₁ j * r j) ≤ 1 + (251 / 256) * (Λ - 1) := by
      have h1 : ((1 / 2 : ℝ) * ∑ j, |Phat i₀ j - Phat i₁ j|) * (Λ - 1) ≤ (251 / 256) * (Λ - 1) :=
        mul_le_mul_of_nonneg_right htv (by linarith)
      linarith
    have hs_ratio : srow i₀ / srow i₁ ≤ (1 + η) / (1 - η) :=
      div_le_div₀ (by linarith) (hsrow_hi i₀) (by linarith) (hsrow_lo i₁)
    have hΛ_le : Λ ≤ ((1 + η) / (1 - η)) * (1 + (251 / 256) * (Λ - 1)) := by
      conv_lhs => rw [hratio]
      have hden_pos : 0 < ∑ j, Phat i₁ j * r j :=
        Finset.sum_pos (fun j _ => mul_pos (div_pos (hPt_pos i₁ j) (hsrow_pos i₁)) (div_pos (hd.1 j) (hd0.1 j))) hne_univ
      have hnum_nn : 0 ≤ (∑ j, Phat i₀ j * r j) / (∑ j, Phat i₁ j * r j) :=
        div_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hPhat_nn i₀ j) (le_of_lt (div_pos (hd.1 j) (hd0.1 j)))))
          (le_of_lt hden_pos)
      exact mul_le_mul hs_ratio hinner hnum_nn
        (div_nonneg (show 0 ≤ 1 + η by linarith) (show 0 ≤ 1 - η by linarith))
    have hmul := mul_le_mul_of_nonneg_left hΛ_le (show 0 ≤ 1 - η by linarith)
    have hcancel : (1 - η) * (((1 + η) / (1 - η)) * (1 + (251 / 256) * (Λ - 1))) =
        (1 + η) * (1 + (251 / 256) * (Λ - 1)) := by
      field_simp [show (1 - η) ≠ 0 by linarith]
    rw [hcancel] at hmul
    -- ((1 - η) - (1 + η)*(251/256)) * (Λ - 1) ≤ 2 η, and coef ≥ 3/512 since η ≤ 1/1024
    have hcoef : (3 / 512 : ℝ) ≤ (1 - η) - (1 + η) * (251 / 256) := by linarith
    have hid : (1 - η) * Λ - (1 + η) * (1 + 251 / 256 * (Λ - 1)) =
        ((1 - η) - (1 + η) * (251 / 256)) * (Λ - 1) - 2 * η := by ring
    have hstep := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Λ - 1 by linarith)
    linarith
  -- Deduce |v i| ≤ 256 * η = 2^17 * a^2 / n^2
  have hη2_le : η ^ 2 ≤ (1 / 1024 : ℝ) * η := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hη_le hη_nn
  have hv_inf : ∀ i : Fin (m + 1), |logRatio d0 d i| ≤ 2 ^ 17 * a ^ 2 / n ^ 2 := by
    intro i
    have hr_pos : 0 < r i := div_pos (hd.1 i) (hd0.1 i)
    have hri_ub : r i ≤ rmax := hi₁_max i (Finset.mem_univ _)
    have hri_lb : rmin ≤ r i := hi₀_min i (Finset.mem_univ _)
    have hrmax_sq : rmax ^ 2 ≤ Λ / (1 - η) := by
      have : rmax ^ 2 = Λ * (rmin * rmax) := by dsimp [Λ]; field_simp [ne_of_gt hrmin_pos]
      rw [this, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hprod_hi (by linarith)
    have hrmin_sq : (rmin ^ 2)⁻¹ ≤ Λ * (1 + η) := by
      have : (rmin ^ 2)⁻¹ = Λ * (rmin * rmax)⁻¹ := by
        dsimp [Λ]; field_simp [ne_of_gt hrmin_pos, ne_of_gt hrmax_pos]
      rw [this]
      have hinv : (rmin * rmax)⁻¹ ≤ 1 + η := by
        have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + η)) hprod_lo
        rwa [inv_inv] at this
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have hlog_ub : logRatio d0 d i ≤ 256 * η := by
      have h1 : Real.log (r i) ≤ Real.log rmax := Real.log_le_log hr_pos hri_ub
      have h2 : 2 * Real.log rmax ≤ Real.log (Λ / (1 - η)) := by
        have : 2 * Real.log rmax = Real.log (rmax ^ 2) := by
          rw [Real.log_pow]; push_cast; ring
        rw [this]; exact Real.log_le_log (sq_pos_of_pos hrmax_pos) hrmax_sq
      have h3 : Real.log (Λ / (1 - η)) ≤ Λ / (1 - η) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      have h4 : Λ / (1 - η) - 1 ≤ 512 * η := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        have hid : (512 * η + 1) * (1 - η) = 1 + 511 * η - 512 * η ^ 2 := by ring
        linarith
      dsimp [logRatio, r] at h1 ⊢; linarith
    have hlog_lb : -(256 * η) ≤ logRatio d0 d i := by
      have h1 : Real.log rmin ≤ Real.log (r i) := Real.log_le_log hrmin_pos hri_lb
      have h2 : -2 * Real.log rmin ≤ Real.log (Λ * (1 + η)) := by
        have : -2 * Real.log rmin = Real.log ((rmin ^ 2)⁻¹) := by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring
        rw [this]; exact Real.log_le_log (inv_pos.mpr (sq_pos_of_pos hrmin_pos)) hrmin_sq
      have h3 : Real.log (Λ * (1 + η)) ≤ Λ * (1 + η) - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos (by linarith) (by linarith))
      have h4 : Λ * (1 + η) - 1 ≤ 512 * η := by
        have hmul := mul_le_mul_of_nonneg_right (by linarith : Λ ≤ 1 + 350 * η) (by linarith : 0 ≤ 1 + η)
        have hid : (1 + 350 * η) * (1 + η) = 1 + 351 * η + 350 * η ^ 2 := by ring
        linarith
      dsimp [logRatio, r] at h1 ⊢; linarith
    rw [abs_le]
    have h256 : 256 * η = 2 ^ 17 * a ^ 2 / n ^ 2 := by dsimp [η]; ring
    rw [← h256]; exact ⟨hlog_lb, hlog_ub⟩
  have hv_small : ∀ i : Fin (m + 1), |logRatio d0 d i| ≤ 1 / 2 ^ 20 := by
    intro i
    have h1 := hv_inf i
    have h2 : 2 ^ 17 * a ^ 2 / n ^ 2 ≤ 2 ^ 17 * 9 / b ^ 2 := by
      have hsq : a ^ 2 ≤ (3 * b ^ 2) ^ 2 := pow_le_pow_left₀ (cbrtR_nonneg (le_of_lt hΔ_pos)) ha_le 2
      calc 2 ^ 17 * a ^ 2 / n ^ 2
          ≤ 2 ^ 17 * (3 * b ^ 2) ^ 2 / n ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg n)
        _ = 2 ^ 17 * 9 / b ^ 2 := by rw [← hb3]; field_simp [ne_of_gt hb_pos]; ring
    have h3 : 2 ^ 17 * 9 / b ^ 2 ≤ 1 / 2 ^ 20 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (by norm_num)]; linarith
    linarith
  -- Step 2: ℓ² bound on v via (I + P₀) v = -ε - v * ε - E v - R
  let v : Fin (m + 1) → ℝ := logRatio d0 d
  have hv_l2 : ∑ i : Fin (m + 1), v i ^ 2 ≤ (2 ^ 15) ^ 2 * a ^ 5 / n ^ 4 := by
    set V : ℝ := Real.sqrt (∑ i : Fin (m + 1), v i ^ 2)
    have hV2 : V ^ 2 = ∑ i : Fin (m + 1), v i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
    -- Exact identity: ((I + P₀) v)_i = -(ε_i + v_i * ε_i + ∑_j E_{i,j} v_j + ∑_j ρ_{i,j} Pt_{i,j})
    let ρ : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
      Real.exp (v i + v j) - 1 - (v i + v j)
    have hρ_le : ∀ i j, |ρ i j| ≤ (1 / 512 : ℝ) * (|v i| + |v j|) := by
      intro i j
      have hsum_le : |v i + v j| ≤ 1 / 2 :=
        le_trans (abs_add_le _ _) (by linarith [hv_small i, hv_small j])
      have hsq := abs_exp_sub_one_sub_le_sq hsum_le
      have hle2 : |v i + v j| ≤ 1 / 512 :=
        le_trans (abs_add_le _ _) (by linarith [hv_small i, hv_small j])
      have h1 : (v i + v j) ^ 2 ≤ (1 / 512 : ℝ) * (|v i| + |v j|) := by
        rw [← sq_abs, sq]
        exact le_trans (mul_le_mul hle2 (abs_add_le (v i) (v j)) (abs_nonneg _) (by norm_num)) (le_refl _)
      exact le_trans hsq h1
    have hlin_id : ∀ i : Fin (m + 1),
        v i + ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j * v j =
          -(rowPert d0 π i + v i * rowPert d0 π i +
            (∑ j : Fin (m + 1), pertE d0 π i j * v j) +
            (∑ j : Fin (m + 1), ρ i j * Pt i j)) := by
      intro i
      have hsum1 : ∑ j : Fin (m + 1), Real.exp (v i + v j) * Pt i j = 1 := by
        have h := hd.2 i
        rw [Finset.mul_sum] at h
        rw [← h]
        apply Finset.sum_congr rfl; intro j _
        dsimp [v, logRatio, Pt, scaledMatrix]
        rw [Real.exp_add, Real.exp_log (div_pos (hd.1 i) (hd0.1 i)),
          Real.exp_log (div_pos (hd.1 j) (hd0.1 j))]
        field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 j)]
      have hexp_pt : ∀ j : Fin (m + 1), Real.exp (v i + v j) * Pt i j =
          scaledMatrix (T0 m) d0 i j + pertE d0 π i j +
          v i * scaledMatrix (T0 m) d0 i j + v i * pertE d0 π i j +
          scaledMatrix (T0 m) d0 i j * v j + pertE d0 π i j * v j +
          ρ i j * Pt i j := by
        intro j
        have h1 : Real.exp (v i + v j) = 1 + v i + v j + ρ i j := by dsimp [ρ]; ring
        rw [h1, hPt_eq i j]; ring
      simp_rw [hexp_pt, Finset.sum_add_distrib] at hsum1
      have hP0_row : ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
        dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      rw [hP0_row, ← Finset.mul_sum, hP0_row, mul_one, ← Finset.mul_sum] at hsum1
      change 1 + rowPert d0 π i + v i + v i * rowPert d0 π i +
        (∑ j, scaledMatrix (T0 m) d0 i j * v j) + (∑ j, pertE d0 π i j * v j) +
        (∑ j, ρ i j * Pt i j) = 1 at hsum1
      linarith
    have hnorm_add : ∀ f g : Fin (m + 1) → ℝ,
        Real.sqrt (∑ i, (f i + g i) ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) := by
      intro f g
      have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ f g
      have hnn1 : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hnn2 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hexp : ∑ i, (f i + g i) ^ 2 = (∑ i, f i ^ 2) + 2 * (∑ i, f i * g i) + (∑ i, g i ^ 2) := by
        have : ∀ i, (f i + g i) ^ 2 = f i ^ 2 + 2 * (f i * g i) + g i ^ 2 := fun i => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      linarith
    -- Term 2: ‖v * ε‖₂ ≤ η * V ≤ (1 / 1024) * V
    have ht2 : Real.sqrt (∑ i, (v i * rowPert d0 π i) ^ 2) ≤ (1 / 1024 : ℝ) * V := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hV2, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have h1 : (rowPert d0 π i) ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (heps_inf i) hη_le) 2
      rw [mul_pow, mul_comm (v i ^ 2)]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    -- Term 3: ‖E v‖₂ ≤ ‖E‖_F * V ≤ (512 / q) * V ≤ (1 / 1024) * V
    have ht3 : Real.sqrt (∑ i, (∑ j, pertE d0 π i j * v j) ^ 2) ≤ (1 / 1024 : ℝ) * V := by
      have hEF_le : ∑ i, ∑ j, (pertE d0 π i j) ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := by
        have h1 : 128 * Real.sqrt (quadDisp π : ℝ) / (n * Real.sqrt n) ≤ 1 / 1024 := by
          calc 128 * Real.sqrt (quadDisp π : ℝ) / (n * Real.sqrt n)
              ≤ 128 * (4 * n) / (n * Real.sqrt n) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (by positivity)
            _ = 512 / Real.sqrt n := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
            _ ≤ 1 / 1024 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
        exact le_trans hE_frob (pow_le_pow_left₀ (by positivity) h1 2)
      rw [Real.sqrt_le_left (by positivity), mul_pow, hV2]
      calc ∑ i, (∑ j, pertE d0 π i j * v j) ^ 2
          ≤ ∑ i, (∑ j, (pertE d0 π i j) ^ 2) * (∑ j, v j ^ 2) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        _ = (∑ i, ∑ j, (pertE d0 π i j) ^ 2) * (∑ j, v j ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 1024 : ℝ) ^ 2 * ∑ j, v j ^ 2 :=
            mul_le_mul_of_nonneg_right hEF_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    -- Term 4: ‖R‖₂ ≤ (1 / 180) * V
    have ht4 : Real.sqrt (∑ i, (∑ j, ρ i j * Pt i j) ^ 2) ≤ (1 / 180 : ℝ) * V := by
      have hpt : ∀ i, |∑ j, ρ i j * Pt i j| ≤
          (1 / 512 : ℝ) * (srow i * |v i| + ∑ j, Pt i j * |v j|) := by
        intro i
        calc |∑ j, ρ i j * Pt i j|
            ≤ ∑ j, |ρ i j * Pt i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, ((1 / 512 : ℝ) * (|v i| + |v j|)) * Pt i j := by
              apply Finset.sum_le_sum; intro j _
              rw [abs_mul, abs_of_pos (hPt_pos i j)]
              exact mul_le_mul_of_nonneg_right (hρ_le i j) (le_of_lt (hPt_pos i j))
          _ = (1 / 512 : ℝ) * ((∑ j, Pt i j) * |v i| + ∑ j, Pt i j * |v j|) := by
              have h1 : ∀ j, (1 / 512 : ℝ) * (|v i| + |v j|) * Pt i j =
                  (1 / 512 : ℝ) * (Pt i j * |v i| + Pt i j * |v j|) := fun j => by ring
              simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (1 / 512 : ℝ) * (srow i * |v i| + ∑ j, Pt i j * |v j|) := by rw [hPt_row i]
      have hPt_op : ∑ i, (∑ j, Pt i j * |v j|) ^ 2 ≤ (1 + η) ^ 2 * V ^ 2 := by
        have hrow_cs : ∀ i, (∑ j, Pt i j * |v j|) ^ 2 ≤ srow i * ∑ j, Pt i j * v j ^ 2 := by
          intro i
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j => Real.sqrt (Pt i j)) (fun j => Real.sqrt (Pt i j) * |v j|)
          have hl : ∀ j, Real.sqrt (Pt i j) * (Real.sqrt (Pt i j) * |v j|) = Pt i j * |v j| := fun j => by
            rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (hPt_pos i j))]
          have hr1 : ∑ j, Real.sqrt (Pt i j) ^ 2 = srow i := by
            simp_rw [Real.sq_sqrt (le_of_lt (hPt_pos i _))]; exact hPt_row i
          have hr2 : ∑ j, (Real.sqrt (Pt i j) * |v j|) ^ 2 = ∑ j, Pt i j * v j ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            rw [mul_pow, Real.sq_sqrt (le_of_lt (hPt_pos i j)), sq_abs]
          simpa only [hl, hr1, hr2] using h
        have hPt_symm : ∀ i j, Pt i j = Pt j i := fun i j => by
          dsimp [Pt, scaledMatrix]; rw [toeplitzMatrix_symm]; ring
        calc ∑ i, (∑ j, Pt i j * |v j|) ^ 2
            ≤ ∑ i, srow i * ∑ j, Pt i j * v j ^ 2 := Finset.sum_le_sum (fun i _ => hrow_cs i)
          _ ≤ ∑ i, (1 + η) * ∑ j, Pt i j * v j ^ 2 :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hsrow_hi i)
                (Finset.sum_nonneg (fun j _ => mul_nonneg (le_of_lt (hPt_pos i j)) (sq_nonneg _))))
          _ = (1 + η) * ∑ j, (∑ i, Pt i j) * v j ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
          _ ≤ (1 + η) * ∑ j, (1 + η) * v j ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              apply Finset.sum_le_sum; intro j _
              have hcol_j : ∑ i, Pt i j = srow j := by
                have : ∀ i, Pt i j = Pt j i := fun i => hPt_symm i j
                simp_rw [this]; exact hPt_row j
              rw [hcol_j]; exact mul_le_mul_of_nonneg_right (hsrow_hi j) (sq_nonneg _)
          _ = (1 + η) ^ 2 * V ^ 2 := by rw [← Finset.mul_sum, hV2]; ring
      rw [Real.sqrt_le_left (by positivity), mul_pow]
      have hsq2 : ∀ i, (∑ j, ρ i j * Pt i j) ^ 2 ≤
          2 * (1 / 512 : ℝ) ^ 2 * ((1 + η) ^ 2 * v i ^ 2 + (∑ j, Pt i j * |v j|) ^ 2) := by
        intro i
        have h1 : (∑ j, ρ i j * Pt i j) ^ 2 ≤
            (1 / 512 : ℝ) ^ 2 * (srow i * |v i| + ∑ j, Pt i j * |v j|) ^ 2 := by
          rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2
        have h2 : (srow i * |v i| + ∑ j, Pt i j * |v j|) ^ 2 ≤
            2 * ((srow i * |v i|) ^ 2 + (∑ j, Pt i j * |v j|) ^ 2) := by
          have hid : 2 * ((srow i * |v i|) ^ 2 + (∑ j, Pt i j * |v j|) ^ 2) -
              (srow i * |v i| + ∑ j, Pt i j * |v j|) ^ 2 =
              (srow i * |v i| - ∑ j, Pt i j * |v j|) ^ 2 := by ring
          linarith [sq_nonneg (srow i * |v i| - ∑ j, Pt i j * |v j|)]
        have h3 : (srow i * |v i|) ^ 2 ≤ (1 + η) ^ 2 * v i ^ 2 := by
          rw [mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt (hsrow_pos i)) (hsrow_hi i) 2) (sq_nonneg _)
        calc (∑ j, ρ i j * Pt i j) ^ 2
            ≤ (1 / 512 : ℝ) ^ 2 * (srow i * |v i| + ∑ j, Pt i j * |v j|) ^ 2 := h1
          _ ≤ (1 / 512 : ℝ) ^ 2 * (2 * ((srow i * |v i|) ^ 2 + (∑ j, Pt i j * |v j|) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 / 512 : ℝ) ^ 2 * (2 * ((1 + η) ^ 2 * v i ^ 2 + (∑ j, Pt i j * |v j|) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (by norm_num)) (by positivity)
          _ = 2 * (1 / 512 : ℝ) ^ 2 * ((1 + η) ^ 2 * v i ^ 2 + (∑ j, Pt i j * |v j|) ^ 2) := by ring
      calc ∑ i, (∑ j, ρ i j * Pt i j) ^ 2
          ≤ ∑ i, 2 * (1 / 512 : ℝ) ^ 2 * ((1 + η) ^ 2 * v i ^ 2 + (∑ j, Pt i j * |v j|) ^ 2) :=
            Finset.sum_le_sum (fun i _ => hsq2 i)
        _ = 2 * (1 / 512 : ℝ) ^ 2 * ((1 + η) ^ 2 * V ^ 2 + ∑ i, (∑ j, Pt i j * |v j|) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hV2]
        _ ≤ 2 * (1 / 512 : ℝ) ^ 2 * ((1 + η) ^ 2 * V ^ 2 + (1 + η) ^ 2 * V ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hPt_op) (by positivity)
        _ = (4 * (1 / 512 : ℝ) ^ 2 * (1 + η) ^ 2) * V ^ 2 := by ring
        _ ≤ (1 / 180 : ℝ) ^ 2 * V ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg V)
            have h1η : (1 + η) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith
    -- Combine: (3/128) * V ≤ ‖(I+P0)v‖₂ ≤ ‖ε‖₂ + (1/1024 + 1/1024 + 1/180) * V
    have hlhs : (3 / 128 : ℝ) * V ≤
        Real.sqrt (∑ i, (v i + ∑ j, scaledMatrix (T0 m) d0 i j * v j) ^ 2) := by
      rw [Real.le_sqrt (mul_nonneg (by norm_num) hV_nn) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), mul_pow, hV2]
      exact norm_add_P0_mulVec_ge hm3 hd0 v
    have hrhs : Real.sqrt (∑ i, (v i + ∑ j, scaledMatrix (T0 m) d0 i j * v j) ^ 2) ≤
        Real.sqrt (∑ i, (rowPert d0 π i) ^ 2) + (1 / 1024 + 1 / 1024 + 1 / 180 : ℝ) * V := by
      have hneg_sq : ∑ i, (v i + ∑ j, scaledMatrix (T0 m) d0 i j * v j) ^ 2 =
          ∑ i, ((rowPert d0 π i + v i * rowPert d0 π i) +
            ((∑ j, pertE d0 π i j * v j) + (∑ j, ρ i j * Pt i j))) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [hlin_id i]; ring
      rw [hneg_sq]
      have h1 := hnorm_add (fun i => rowPert d0 π i + v i * rowPert d0 π i)
        (fun i => (∑ j, pertE d0 π i j * v j) + (∑ j, ρ i j * Pt i j))
      have h2 := hnorm_add (fun i => rowPert d0 π i) (fun i => v i * rowPert d0 π i)
      have h3 := hnorm_add (fun i => ∑ j, pertE d0 π i j * v j) (fun i => ∑ j, ρ i j * Pt i j)
      linarith
    -- 3/128 - (1/1024 + 1/1024 + 1/180) = 0.0234375 - 0.00750868 = 0.0159288 > 1/64 = 0.015625!
    have hV_le : V ≤ 64 * Real.sqrt (∑ i, (rowPert d0 π i) ^ 2) := by linarith
    have hV2_le : V ^ 2 ≤ (64 * Real.sqrt (∑ i, (rowPert d0 π i) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hV_nn hV_le 2
    rw [hV2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hV2_le
    calc ∑ i, v i ^ 2 ≤ 64 ^ 2 * ∑ i, (rowPert d0 π i) ^ 2 := hV2_le
      _ ≤ 64 ^ 2 * (512 ^ 2 * a ^ 5 / n ^ 4) := mul_le_mul_of_nonneg_left heps_l2 (by positivity)
      _ = (2 ^ 15) ^ 2 * a ^ 5 / n ^ 4 := by ring
  exact ⟨hv_inf, hv_small, hv_l2⟩

/-! ### 4. Lemma 5.2(iv)–(vi): Norms of `X`, Segment Regularity `(H1)–(H3)`, and Capacity Lower Bound -/

set_option maxHeartbeats 800000 in
/-- **Lemma 5.2(iv)**: Entrywise, column `ℓ²`, Frobenius, and column `ℓ¹` bounds on `X = P(π) - P₀`. -/
theorem lemma_5_2_iv {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 d : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let s : ℝ := Real.sqrt (quadDisp π : ℝ)
    let q : ℝ := Real.sqrt n
    (∀ i j, |matDiff d0 d π i j| ≤ 128 * s / n ^ 2) ∧
    (∀ j, ∑ i : Fin (m + 1), (matDiff d0 d π i j) ^ 2 ≤ (4096 * s / n ^ 2) ^ 2) ∧
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (matDiff d0 d π i j) ^ 2 ≤ (256 * s / (n * q)) ^ 2) ∧
    (∀ j, ∑ i : Fin (m + 1), |matDiff d0 d π i j| ≤ 1 / 4096) := by
  intro n s q
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hroots := regime2_root_bounds hm π hΔ1 hΔ2
  rcases hroots with ⟨hb_ge, hq_ge, ha_le, ha2_le, hs_le, hF_le⟩
  change (2 ^ 22 : ℝ) ≤ cbrtR n at hb_ge
  change (2 ^ 33 : ℝ) ≤ q at hq_ge
  change cbrtR (quadDisp π : ℝ) ≤ 3 * cbrtR n ^ 2 at ha_le
  change cbrtR (quadDisp π : ℝ) ^ 2 ≤ 2 * cbrtR n * s at ha2_le
  change s ≤ 4 * n at hs_le
  have hn_ge : (2 ^ 66 : ℝ) ≤ n := by
    have : (2 ^ 66 : ℕ) ≤ m + 1 := hm
    dsimp [n]; exact_mod_cast this
  have hn_pos : 0 < n := by positivity
  have hΔ_pos : 0 < (quadDisp π : ℝ) := by
    have : (0 : ℤ) < quadDisp π := by omega
    exact_mod_cast this
  have ha3 : cbrtR (quadDisp π : ℝ) ^ 3 = (quadDisp π : ℝ) := cbrtR_cube (le_of_lt hΔ_pos)
  have hb3 : cbrtR n ^ 3 = n := cbrtR_cube (le_of_lt hn_pos)
  have hs2 : s ^ 2 = (quadDisp π : ℝ) := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hq2 : q ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hb_pos : 0 < cbrtR n := cbrtR_pos hn_pos
  have hb2_ge : (2 ^ 44 : ℝ) ≤ cbrtR n ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ 22) hb_ge 2
    linarith [show ((2 ^ 22 : ℝ) ^ 2) = 2 ^ 44 by norm_num]
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hn_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have h52i := lemma_5_2_i hm1 π hd0
  rcases h52i with ⟨hE_inf, hE_col2, hE_frob, hE_col1⟩
  have h52iii := lemma_5_2_iii hm π hΔ1 hΔ2 hd0 hd
  rcases h52iii with ⟨hv_inf, hv_small, hv_l2⟩
  let v := logRatio d0 d
  let Pt := scaledMatrix (toeplitzMatrix π) d0
  have hPt_eq : ∀ i j, Pt i j = scaledMatrix (T0 m) d0 i j + pertE d0 π i j := fun i j => by
    dsimp [Pt, scaledMatrix, pertE]; ring
  have hPt_pos : ∀ i j, 0 < Pt i j := fun i j =>
    mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos π i j)) (hd0.1 j)
  have hP0_le : ∀ i j, scaledMatrix (T0 m) d0 i j < 64 / n := scaledMatrix_lt_64_div_n hm1 1 hd0
  have hP0_nn : ∀ i j, 0 ≤ scaledMatrix (T0 m) d0 i j := fun i j =>
    le_of_lt (mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos 1 i j)) (hd0.1 j))
  -- Exact decomposition: X i j = E i j + (exp(v i + v j) - 1) * Pt i j
  have hX_eq : ∀ i j, matDiff d0 d π i j = pertE d0 π i j + (Real.exp (v i + v j) - 1) * Pt i j := by
    intro i j
    have hPpi : scaledMatrix (toeplitzMatrix π) d i j = Real.exp (v i + v j) * Pt i j := by
      dsimp [scaledMatrix, Pt, v, logRatio]
      rw [Real.exp_add, Real.exp_log (div_pos (hd.1 i) (hd0.1 i)),
        Real.exp_log (div_pos (hd.1 j) (hd0.1 j))]
      field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 j)]
    dsimp [matDiff]; rw [hPpi, hPt_eq i j]; ring
  have hX_abs_pt : ∀ i j, |matDiff d0 d π i j| ≤
      |pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) := by
    intro i j
    rw [hX_eq i j]
    have hsum : |v i + v j| ≤ 1 / 2 := le_trans (abs_add_le _ _) (by linarith [hv_small i, hv_small j])
    have hexp := le_trans (abs_exp_sub_one_le_two_mul hsum) (mul_le_mul_of_nonneg_left (abs_add_le (v i) (v j)) (by norm_num))
    have hPt_le : Pt i j ≤ scaledMatrix (T0 m) d0 i j + |pertE d0 π i j| := by
      rw [hPt_eq]; linarith [le_abs_self (pertE d0 π i j)]
    calc |pertE d0 π i j + (Real.exp (v i + v j) - 1) * Pt i j|
        ≤ |pertE d0 π i j| + |(Real.exp (v i + v j) - 1) * Pt i j| := abs_add_le _ _
      _ = |pertE d0 π i j| + |Real.exp (v i + v j) - 1| * Pt i j := by rw [abs_mul, abs_of_pos (hPt_pos i j)]
      _ ≤ |pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) :=
          add_le_add le_rfl (mul_le_mul hexp hPt_le (le_of_lt (hPt_pos i j)) (by positivity))
  -- Useful algebraic bounds: a^2 / n ≤ 2 * s / b^2 and a^5 / n^2 ≤ 9 * s^2 / b^2
  have ha2_div_n : cbrtR (quadDisp π : ℝ) ^ 2 / n ≤ 2 * s / cbrtR n ^ 2 := by
    rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hb_pos)]
    conv_rhs => rw [← hb3]
    calc cbrtR (quadDisp π : ℝ) ^ 2 * cbrtR n ^ 2
        ≤ (2 * cbrtR n * s) * cbrtR n ^ 2 := mul_le_mul_of_nonneg_right ha2_le (sq_nonneg (cbrtR n))
      _ = 2 * s * cbrtR n ^ 3 := by ring
  have ha5_div_n2 : cbrtR (quadDisp π : ℝ) ^ 5 / n ^ 2 ≤ 9 * s ^ 2 / cbrtR n ^ 2 := by
    have h1 : cbrtR (quadDisp π : ℝ) ^ 5 = cbrtR (quadDisp π : ℝ) ^ 2 * s ^ 2 :=
      calc cbrtR (quadDisp π : ℝ) ^ 5
          = cbrtR (quadDisp π : ℝ) ^ 2 * cbrtR (quadDisp π : ℝ) ^ 3 := by ring
        _ = cbrtR (quadDisp π : ℝ) ^ 2 * s ^ 2 := by rw [ha3, hs2]
    have h2 : cbrtR (quadDisp π : ℝ) ^ 2 ≤ (3 * cbrtR n ^ 2) ^ 2 :=
      pow_le_pow_left₀ (cbrtR_nonneg (le_of_lt hΔ_pos)) ha_le 2
    rw [h1, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (sq_pos_of_pos hb_pos)]
    conv_rhs => rw [← hb3]
    calc cbrtR (quadDisp π : ℝ) ^ 2 * s ^ 2 * cbrtR n ^ 2
        = cbrtR (quadDisp π : ℝ) ^ 2 * (s ^ 2 * cbrtR n ^ 2) := by ring
      _ ≤ (3 * cbrtR n ^ 2) ^ 2 * (s ^ 2 * cbrtR n ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg s) (sq_nonneg (cbrtR n)))
      _ = 9 * s ^ 2 * (cbrtR n ^ 3) ^ 2 := by ring
  have hv_l2_s : ∑ i : Fin (m + 1), v i ^ 2 ≤ (3 * 2 ^ 15 * s / (cbrtR n * n)) ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ (2 ^ 15) ^ 2 * cbrtR (quadDisp π : ℝ) ^ 5 / n ^ 4 := hv_l2
      _ = (2 ^ 15) ^ 2 * (cbrtR (quadDisp π : ℝ) ^ 5 / n ^ 2) / n ^ 2 := by ring
      _ ≤ (2 ^ 15) ^ 2 * (9 * s ^ 2 / cbrtR n ^ 2) / n ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha5_div_n2 (by positivity)) (sq_nonneg n)
      _ = (3 * 2 ^ 15 * s / (cbrtR n * n)) ^ 2 := by ring
  -- 1. Entrywise |X i j| ≤ 128 * s / n^2
  have hX_inf : ∀ i j, |matDiff d0 d π i j| ≤ 128 * s / n ^ 2 := by
    intro i j
    have hPt_ub : scaledMatrix (T0 m) d0 i j + |pertE d0 π i j| ≤ 448 / n := by
      have hE_ub : |pertE d0 π i j| ≤ 384 / n := by
        calc |pertE d0 π i j| ≤ 96 * s / n ^ 2 := hE_inf i j
          _ ≤ 96 * (4 * n) / n ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (sq_nonneg n)
          _ = 384 / n := by field_simp [ne_of_gt hn_pos]; ring
      have hP := hP0_le i j
      have hsum : 64 / n + 384 / n = 448 / n := by ring
      linarith
    have hv_sum : 2 * (|v i| + |v j|) ≤ 4 * (2 ^ 17 * cbrtR (quadDisp π : ℝ) ^ 2 / n ^ 2) := by
      linarith [hv_inf i, hv_inf j]
    have hextra : 4 * (2 ^ 17 * cbrtR (quadDisp π : ℝ) ^ 2 / n ^ 2) * (448 / n) ≤ 32 * s / n ^ 2 := by
      have hcoef : 4 * 2 ^ 17 * 448 * (2 / cbrtR n ^ 2) ≤ 32 := by
        have : 4 * 2 ^ 17 * 448 * (2 / cbrtR n ^ 2) = 469762048 / cbrtR n ^ 2 := by ring
        rw [this, div_le_iff₀ (sq_pos_of_pos hb_pos)]; linarith
      calc 4 * (2 ^ 17 * cbrtR (quadDisp π : ℝ) ^ 2 / n ^ 2) * (448 / n)
          = (4 * 2 ^ 17 * 448) * (cbrtR (quadDisp π : ℝ) ^ 2 / n) / n ^ 2 := by ring
        _ ≤ (4 * 2 ^ 17 * 448) * (2 * s / cbrtR n ^ 2) / n ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_div_n (by positivity)) (sq_nonneg n)
        _ = (4 * 2 ^ 17 * 448 * (2 / cbrtR n ^ 2)) * (s / n ^ 2) := by ring
        _ ≤ 32 * (s / n ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 32 * s / n ^ 2 := by ring
    calc |matDiff d0 d π i j|
        ≤ |pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) := hX_abs_pt i j
      _ ≤ 96 * s / n ^ 2 + 4 * (2 ^ 17 * cbrtR (quadDisp π : ℝ) ^ 2 / n ^ 2) * (448 / n) :=
          add_le_add (hE_inf i j) (mul_le_mul hv_sum hPt_ub (add_nonneg (hP0_nn i j) (abs_nonneg _)) (by positivity))
      _ ≤ 96 * s / n ^ 2 + 32 * s / n ^ 2 := add_le_add le_rfl hextra
      _ = 128 * s / n ^ 2 := by ring
  -- 2. Column ℓ² bound: ∑_i X_{i,j}^2 ≤ (4096 * s / n^2)^2 (via weighted Cauchy–Schwarz!)
  have hX_col2 : ∀ j, ∑ i : Fin (m + 1), (matDiff d0 d π i j) ^ 2 ≤ (4096 * s / n ^ 2) ^ 2 := by
    intro j
    have hP0_col_sq : ∑ i : Fin (m + 1), scaledMatrix (T0 m) d0 i j ^ 2 ≤ 64 / n := by
      have hP0_col1 : ∑ i : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
        have hsym : ∀ i, scaledMatrix (T0 m) d0 i j = scaledMatrix (T0 m) d0 j i := fun i => by
          dsimp [scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
        simp_rw [hsym]; dsimp [scaledMatrix]
        have h := hd0.2 j; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      calc ∑ i, scaledMatrix (T0 m) d0 i j ^ 2
          ≤ ∑ i, (64 / n) * scaledMatrix (T0 m) d0 i j := by
            apply Finset.sum_le_sum; intro i _; rw [sq]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hP0_le i j)) (hP0_nn i j)
        _ = (64 / n) * 1 := by rw [← Finset.mul_sum, hP0_col1]
        _ = 64 / n := mul_one _
    have hPt_ub : ∀ i, scaledMatrix (T0 m) d0 i j + |pertE d0 π i j| ≤ 448 / n := fun i => by
      have hE_ub : |pertE d0 π i j| ≤ 384 / n := by
        calc |pertE d0 π i j| ≤ 96 * s / n ^ 2 := hE_inf i j
          _ ≤ 96 * (4 * n) / n ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (sq_nonneg n)
          _ = 384 / n := by field_simp [ne_of_gt hn_pos]; ring
      have hP := hP0_le i j
      have hsum : 64 / n + 384 / n = 448 / n := by ring
      linarith
    have hpt2 : ∀ i, (matDiff d0 d π i j) ^ 2 ≤
        16 * (pertE d0 π i j) ^ 2 +
        64 * (448 / n) ^ 2 * v i ^ 2 +
        v j ^ 2 * ((36 / 7 : ℝ) * scaledMatrix (T0 m) d0 i j ^ 2 + (288 / 7 : ℝ) * (pertE d0 π i j) ^ 2) := by
      intro i
      have h1 : (matDiff d0 d π i j) ^ 2 ≤
          (|pertE d0 π i j| + 2 * |v i| * (448 / n) +
            2 * |v j| * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := hX_abs_pt i j
        have hmul : 2 * |v i| * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) ≤ 2 * |v i| * (448 / n) :=
          mul_le_mul_of_nonneg_left (hPt_ub i) (by positivity)
        linarith
      have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 16 * x ^ 2 + 16 * y ^ 2 + (8 / 7 : ℝ) * z ^ 2 := fun x y z => by
        have hid : (16 * x ^ 2 + 16 * y ^ 2 + (8 / 7 : ℝ) * z ^ 2) - (x + y + z) ^ 2 =
            (x - y) ^ 2 + 14 * (x - z / 14) ^ 2 + 14 * (y - z / 14) ^ 2 := by ring
        linarith [sq_nonneg (x - y), sq_nonneg (x - z / 14), sq_nonneg (y - z / 14)]
      have hsq2 : (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) ^ 2 ≤
          (9 / 8 : ℝ) * scaledMatrix (T0 m) d0 i j ^ 2 + 9 * (pertE d0 π i j) ^ 2 := by
        have hid : ((9 / 8 : ℝ) * scaledMatrix (T0 m) d0 i j ^ 2 + 9 * |pertE d0 π i j| ^ 2) -
            (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) ^ 2 =
            (1 / 8 : ℝ) * (scaledMatrix (T0 m) d0 i j - 8 * |pertE d0 π i j|) ^ 2 := by ring
        rw [sq_abs] at hid
        linarith [sq_nonneg (scaledMatrix (T0 m) d0 i j - 8 * |pertE d0 π i j|)]
      have h2 := hsq3 |pertE d0 π i j| (2 * |v i| * (448 / n))
        (2 * |v j| * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|))
      have h3 : (8 / 7 : ℝ) * (2 * |v j| * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 ≤
          v j ^ 2 * ((36 / 7 : ℝ) * scaledMatrix (T0 m) d0 i j ^ 2 + (288 / 7 : ℝ) * (pertE d0 π i j) ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]
        have hmul := mul_le_mul_of_nonneg_left hsq2 (show 0 ≤ (8 / 7 : ℝ) * (2 ^ 2 * v j ^ 2) by positivity)
        linarith
      have h4 : (2 * |v i| * (448 / n)) ^ 2 = 4 * (448 / n) ^ 2 * v i ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      have h5 : |pertE d0 π i j| ^ 2 = (pertE d0 π i j) ^ 2 := sq_abs _
      linarith
    have hE_col2_le : ∑ i, (pertE d0 π i j) ^ 2 ≤ 1 / n := by
      calc ∑ i, (pertE d0 π i j) ^ 2 ≤ (128 * s / n ^ 2) ^ 2 := hE_col2 j
        _ ≤ (128 * (4 * n) / n ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (sq_nonneg n)) 2
        _ = 262144 / n ^ 2 := by field_simp [ne_of_gt hn_pos]; ring
        _ ≤ 1 / n := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
            have := mul_le_mul_of_nonneg_right (by linarith : (262144 : ℝ) ≤ n) (le_of_lt hn_pos)
            linarith [show n * n = n ^ 2 by ring]
    have htermB : 64 * (448 / n) ^ 2 * ∑ i, v i ^ 2 ≤ (512 * s / n ^ 2) ^ 2 := by
      have hcoef : 64 * 448 ^ 2 * (3 * 2 ^ 15) ^ 2 / cbrtR n ^ 2 ≤ 512 ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hb_pos)]; linarith
      calc 64 * (448 / n) ^ 2 * ∑ i, v i ^ 2
          ≤ 64 * (448 / n) ^ 2 * (3 * 2 ^ 15 * s / (cbrtR n * n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hv_l2_s (by positivity)
        _ = (64 * 448 ^ 2 * (3 * 2 ^ 15) ^ 2 / cbrtR n ^ 2) * (s ^ 2 / n ^ 4) := by ring
        _ ≤ 512 ^ 2 * (s ^ 2 / n ^ 4) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (512 * s / n ^ 2) ^ 2 := by ring
    have htermC : v j ^ 2 * ((36 / 7 : ℝ) * (64 / n) + (288 / 7 : ℝ) * (1 / n)) ≤ (3072 * s / n ^ 2) ^ 2 := by
      have hvj2 : v j ^ 2 ≤ (2 ^ 18 * cbrtR n * s / n ^ 2) ^ 2 := by
        have h1 : |v j| ≤ 2 ^ 18 * cbrtR n * s / n ^ 2 :=
          calc |v j| ≤ 2 ^ 17 * cbrtR (quadDisp π : ℝ) ^ 2 / n ^ 2 := hv_inf j
            _ ≤ 2 ^ 17 * (2 * cbrtR n * s) / n ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by positivity)) (sq_nonneg n)
            _ = 2 ^ 18 * cbrtR n * s / n ^ 2 := by ring
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hcoef : (2592 / 7 : ℝ) * (2 ^ 18) ^ 2 / cbrtR n ≤ 3072 ^ 2 := by
        rw [div_le_iff₀ hb_pos]; linarith
      calc v j ^ 2 * ((36 / 7 : ℝ) * (64 / n) + (288 / 7 : ℝ) * (1 / n))
          = v j ^ 2 * ((2592 / 7 : ℝ) / n) := by ring
        _ ≤ (2 ^ 18 * cbrtR n * s / n ^ 2) ^ 2 * ((2592 / 7 : ℝ) / n) :=
            mul_le_mul_of_nonneg_right hvj2 (by positivity)
        _ = ((2592 / 7 : ℝ) * (2 ^ 18) ^ 2 * (cbrtR n ^ 2 / n)) * (s ^ 2 / n ^ 4) := by ring
        _ = ((2592 / 7 : ℝ) * (2 ^ 18) ^ 2 / cbrtR n) * (s ^ 2 / n ^ 4) := by
            have hcb : cbrtR n ^ 2 / n = 1 / cbrtR n := by
              rw [div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hb_pos)]
              linarith [show cbrtR n ^ 2 * cbrtR n = cbrtR n ^ 3 by ring, hb3]
            rw [hcb]; ring
        _ ≤ 3072 ^ 2 * (s ^ 2 / n ^ 4) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (3072 * s / n ^ 2) ^ 2 := by ring
    calc ∑ i, (matDiff d0 d π i j) ^ 2
        ≤ ∑ i, (16 * (pertE d0 π i j) ^ 2 + 64 * (448 / n) ^ 2 * v i ^ 2 +
            v j ^ 2 * ((36 / 7 : ℝ) * scaledMatrix (T0 m) d0 i j ^ 2 + (288 / 7 : ℝ) * (pertE d0 π i j) ^ 2)) :=
          Finset.sum_le_sum (fun i _ => hpt2 i)
      _ = 16 * (∑ i, (pertE d0 π i j) ^ 2) + 64 * (448 / n) ^ 2 * (∑ i, v i ^ 2) +
          v j ^ 2 * ((36 / 7 : ℝ) * (∑ i, scaledMatrix (T0 m) d0 i j ^ 2) +
            (288 / 7 : ℝ) * (∑ i, (pertE d0 π i j) ^ 2)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 16 * (128 * s / n ^ 2) ^ 2 + (512 * s / n ^ 2) ^ 2 +
          v j ^ 2 * ((36 / 7 : ℝ) * (64 / n) + (288 / 7 : ℝ) * (1 / n)) := by
          apply add_le_add
          · exact add_le_add (mul_le_mul_of_nonneg_left (hE_col2 j) (by norm_num)) htermB
          · exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hP0_col_sq (by norm_num))
                (mul_le_mul_of_nonneg_left hE_col2_le (by norm_num))) (sq_nonneg _)
      _ ≤ 16 * (128 * s / n ^ 2) ^ 2 + (512 * s / n ^ 2) ^ 2 + (3072 * s / n ^ 2) ^ 2 :=
          add_le_add le_rfl htermC
      _ ≤ (4096 * s / n ^ 2) ^ 2 := by
          have : (16 * 128 ^ 2 + 512 ^ 2 + 3072 ^ 2 : ℝ) ≤ 4096 ^ 2 := by norm_num
          have hfac : 16 * (128 * s / n ^ 2) ^ 2 + (512 * s / n ^ 2) ^ 2 + (3072 * s / n ^ 2) ^ 2 =
              (16 * 128 ^ 2 + 512 ^ 2 + 3072 ^ 2) * (s / n ^ 2) ^ 2 := by ring
          rw [hfac, show (4096 * s / n ^ 2) ^ 2 = 4096 ^ 2 * (s / n ^ 2) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- 3. Sharp direct Frobenius bound: ∑_{i,j} X_{i,j}^2 ≤ (256 * s / (n * q))^2
  have hX_frob : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (matDiff d0 d π i j) ^ 2 ≤ (256 * s / (n * q)) ^ 2 := by
    have hP0_row_sq : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j ^ 2 ≤ 64 / n := by
      intro i
      have hP0_row1 : ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
        dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      calc ∑ j, scaledMatrix (T0 m) d0 i j ^ 2
          ≤ ∑ j, (64 / n) * scaledMatrix (T0 m) d0 i j := by
            apply Finset.sum_le_sum; intro j _; rw [sq]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hP0_le i j)) (hP0_nn i j)
        _ = 64 / n := by rw [← Finset.mul_sum, hP0_row1, mul_one]
    have hE_row_sq : ∀ i, ∑ j : Fin (m + 1), (pertE d0 π i j) ^ 2 ≤ 1 / n := by
      intro i
      have hsym : ∀ j, (pertE d0 π i j) ^ 2 = (pertE d0 π j i) ^ 2 := fun j => by rw [pertE_symm]
      simp_rw [hsym]
      calc ∑ j, (pertE d0 π j i) ^ 2 ≤ (128 * s / n ^ 2) ^ 2 := hE_col2 i
        _ ≤ (128 * (4 * n) / n ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (sq_nonneg n)) 2
        _ = 262144 / n ^ 2 := by field_simp [ne_of_gt hn_pos]; ring
        _ ≤ 1 / n := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
            have := mul_le_mul_of_nonneg_right (by linarith : (262144 : ℝ) ≤ n) (le_of_lt hn_pos)
            linarith [show n * n = n ^ 2 by ring]
    have hpt_frob : ∀ i j, (matDiff d0 d π i j) ^ 2 ≤
        2 * (pertE d0 π i j) ^ 2 +
        32 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
      intro i j
      have h1 : (matDiff d0 d π i j) ^ 2 ≤
          (|pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_abs_pt i j) 2
      have h2 : (|v i| + |v j|) ^ 2 ≤ 2 * (v i ^ 2 + v j ^ 2) := by
        have hid : 2 * (|v i| ^ 2 + |v j| ^ 2) - (|v i| + |v j|) ^ 2 = (|v i| - |v j|) ^ 2 := by ring
        rw [sq_abs, sq_abs] at hid
        linarith [sq_nonneg (|v i| - |v j|)]
      have h3 : (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) ^ 2 ≤
          2 * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
        have hid : 2 * (scaledMatrix (T0 m) d0 i j ^ 2 + |pertE d0 π i j| ^ 2) -
            (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|) ^ 2 =
            (scaledMatrix (T0 m) d0 i j - |pertE d0 π i j|) ^ 2 := by ring
        rw [sq_abs] at hid
        linarith [sq_nonneg (scaledMatrix (T0 m) d0 i j - |pertE d0 π i j|)]
      have h4 : (2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 ≤
          16 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
        rw [mul_pow, mul_pow]
        have := mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
        linarith
      have h5 : (|pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 ≤
          2 * ((pertE d0 π i j) ^ 2 +
            (2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2) := by
        have hid : 2 * (|pertE d0 π i j| ^ 2 +
              (2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2) -
            (|pertE d0 π i j| + 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 =
            (|pertE d0 π i j| - 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) ^ 2 := by ring
        rw [sq_abs] at hid
        linarith [sq_nonneg (|pertE d0 π i j| - 2 * (|v i| + |v j|) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|))]
      linarith
    have hsym_sum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) =
        2 * ∑ i : Fin (m + 1), v i ^ 2 *
          ∑ j : Fin (m + 1), (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
      have hsp_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)) =
          (∑ i, ∑ j, v i ^ 2 * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)) +
          (∑ i, ∑ j, v j ^ 2 * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have hA : ∑ i, ∑ j, v i ^ 2 * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) =
          ∑ i, v i ^ 2 * ∑ j, (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      have hB : ∑ i, ∑ j, v j ^ 2 * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) =
          ∑ j, v j ^ 2 * ∑ i, (scaledMatrix (T0 m) d0 j i ^ 2 + (pertE d0 π j i) ^ 2) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hP0s : scaledMatrix (T0 m) d0 i j = scaledMatrix (T0 m) d0 j i := by
          dsimp [scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
        rw [hP0s, pertE_symm]
      rw [hsp_eq, hA, hB]; ring
    have hextra : 64 * (65 / n) * ∑ i, v i ^ 2 ≤ (128 * s / (n * q)) ^ 2 := by
      have hcoef : 64 * 65 * (3 * 2 ^ 15) ^ 2 / cbrtR n ^ 2 ≤ 128 ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hb_pos)]; linarith
      calc 64 * (65 / n) * ∑ i, v i ^ 2
          ≤ 64 * (65 / n) * (3 * 2 ^ 15 * s / (cbrtR n * n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hv_l2_s (by positivity)
        _ = (64 * 65 * (3 * 2 ^ 15) ^ 2 / cbrtR n ^ 2) * (s ^ 2 / n ^ 3) := by ring
        _ ≤ 128 ^ 2 * (s ^ 2 / n ^ 3) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (128 * s / (n * q)) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, hq2]; ring
    have hrow_sum_le : ∀ i, ∑ j : Fin (m + 1), (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) ≤ 65 / n := by
      intro i
      rw [Finset.sum_add_distrib]
      have h65 : 64 / n + 1 / n = 65 / n := by ring
      linarith [hP0_row_sq i, hE_row_sq i]
    calc ∑ i, ∑ j, (matDiff d0 d π i j) ^ 2
        ≤ ∑ i, ∑ j, (2 * (pertE d0 π i j) ^ 2 +
            32 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt_frob i j))
      _ = 2 * (∑ i, ∑ j, (pertE d0 π i j) ^ 2) +
          64 * ∑ i, v i ^ 2 * ∑ j, (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
          have hadd : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (2 * (pertE d0 π i j) ^ 2 +
               32 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2))) =
              (∑ i, ∑ j, 2 * (pertE d0 π i j) ^ 2) +
              (∑ i, ∑ j, 32 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_add_distrib]
          have h2 : ∑ i, ∑ j, 2 * (pertE d0 π i j) ^ 2 = 2 * ∑ i, ∑ j, (pertE d0 π i j) ^ 2 := by
            simp_rw [← Finset.mul_sum]
          have h32 : ∑ i, ∑ j, 32 * (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) =
              32 * ∑ i, ∑ j, (v i ^ 2 + v j ^ 2) * (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [hadd, h2, h32, hsym_sum]; ring
      _ ≤ 2 * (128 * s / (n * q)) ^ 2 + 64 * (65 / n) * ∑ i, v i ^ 2 := by
          apply add_le_add (mul_le_mul_of_nonneg_left hE_frob (by norm_num))
          calc 64 * ∑ i, v i ^ 2 * ∑ j, (scaledMatrix (T0 m) d0 i j ^ 2 + (pertE d0 π i j) ^ 2)
              ≤ 64 * ∑ i, v i ^ 2 * (65 / n) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow_sum_le i) (sq_nonneg _)))
                  (by norm_num)
            _ = 64 * (65 / n) * ∑ i, v i ^ 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ 2 * (128 * s / (n * q)) ^ 2 + (128 * s / (n * q)) ^ 2 := add_le_add le_rfl hextra
      _ ≤ (256 * s / (n * q)) ^ 2 := by
          have : 2 * (128 * s / (n * q)) ^ 2 + (128 * s / (n * q)) ^ 2 = 3 * 128 ^ 2 * (s / (n * q)) ^ 2 := by ring
          rw [this, show (256 * s / (n * q)) ^ 2 = 256 ^ 2 * (s / (n * q)) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  -- 4. Column ℓ¹ bound: ∑_i |X_{i,j}| ≤ 1 / 4096
  have hX_col1 : ∀ j, ∑ i : Fin (m + 1), |matDiff d0 d π i j| ≤ 1 / 4096 := by
    intro j
    have hE1 : ∑ i : Fin (m + 1), |pertE d0 π i j| ≤ 256 / q := by
      calc ∑ i, |pertE d0 π i j| ≤ 64 * s / (n * q) := hE_col1 j
        _ ≤ 64 * (4 * n) / (n * q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num)) (by positivity)
        _ = 256 / q := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
    have hP0_col1 : ∑ i : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
      have hsym : ∀ i, scaledMatrix (T0 m) d0 i j = scaledMatrix (T0 m) d0 j i := fun i => by
        dsimp [scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
      simp_rw [hsym]; dsimp [scaledMatrix]
      have h := hd0.2 j; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
    have h256q : 256 / q ≤ 1 / 16384 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    calc ∑ i, |matDiff d0 d π i j|
        ≤ ∑ i, (|pertE d0 π i j| + (1 / 16384 : ℝ) * (scaledMatrix (T0 m) d0 i j + |pertE d0 π i j|)) := by
          apply Finset.sum_le_sum; intro i _
          have h1 := hX_abs_pt i j
          have hv2 : 2 * (|v i| + |v j|) ≤ 1 / 16384 := by linarith [hv_small i, hv_small j]
          exact le_trans h1 (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hv2 (add_nonneg (hP0_nn i j) (abs_nonneg _))))
      _ = (∑ i, |pertE d0 π i j|) + (1 / 16384 : ℝ) * (1 + ∑ i, |pertE d0 π i j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hP0_col1]
      _ ≤ 1 / 16384 + (1 / 16384 : ℝ) * (1 + 1 / 16384) := by linarith
      _ ≤ 1 / 4096 := by norm_num
  exact ⟨hX_inf, hX_col2, hX_frob, hX_col1⟩

/-- Uniform regularity conditions `(H1)–(H3)` on a positive symmetric doubly stochastic matrix `P`:
* positive entries, symmetric, doubly stochastic,
* `(H1)`: `P i j ≤ 64 / n`,
* `(H2)`: `colTV P j k ≤ 251 / 256`,
* `(H3)`: every row has at least `7 * n / 10` entries `≥ 1 / (64 * n)`. -/
def IsRegularDS {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 < P i j) ∧
  (∀ i j, P i j = P j i) ∧
  (∀ i, ∑ j : Fin n, P i j = 1) ∧
  (∀ j, ∑ i : Fin n, P i j = 1) ∧
  (∀ i j, P i j ≤ 64 / (n : ℝ)) ∧
  (∀ j k, colTV P j k ≤ 251 / 256) ∧
  (∀ i, 7 * n ≤ 10 * (Finset.univ.filter (fun j : Fin n => 1 / (64 * (n : ℝ)) ≤ P i j)).card)

/-- **Lemma 5.2(v)**: Uniform regularity `(H1)–(H3)` along the entire segment `P(t)`, `t ∈ [0, 1]`. -/
theorem lemma_5_2_v {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 d : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hd : IsSinkhornScaling (toeplitzMatrix π) d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsRegularDS (segMat d0 d π t) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hm3 : 3 ≤ m := by unfold N0_threshold at hm; omega
  have hn_pos : 0 < n := by positivity
  have h52iv := lemma_5_2_iv hm π hΔ1 hΔ2 hd0 hd
  rcases h52iv with ⟨_, _, _, hX_col1⟩
  have hP0_pos : ∀ i j, 0 < scaledMatrix (T0 m) d0 i j := fun i j =>
    mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos 1 i j)) (hd0.1 j)
  have hPpi_pos : ∀ i j, 0 < scaledMatrix (toeplitzMatrix π) d i j := fun i j =>
    mul_pos (mul_pos (hd.1 i) (toeplitzMatrix_pos π i j)) (hd.1 j)
  have hP0_row : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := fun i => by
    dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  have hPpi_row : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (toeplitzMatrix π) d i j = 1 := fun i => by
    dsimp [scaledMatrix]; have h := hd.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  -- 1. Positivity
  have hpos : ∀ i j, 0 < segMat d0 d π t i j := by
    intro i j; dsimp [segMat]
    by_cases ht : t = 0
    · subst ht; simp [hP0_pos i j]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * scaledMatrix (T0 m) d0 i j :=
        mul_nonneg (by linarith) (le_of_lt (hP0_pos i j))
      have h2 : 0 < t * scaledMatrix (toeplitzMatrix π) d i j := mul_pos ht_pos (hPpi_pos i j)
      linarith
  -- 2. Symmetry
  have hsymm : ∀ i j, segMat d0 d π t i j = segMat d0 d π t j i := segMat_symm d0 d π t
  -- 3. Row sums = 1
  have hrow : ∀ i, ∑ j : Fin (m + 1), segMat d0 d π t i j = 1 := by
    intro i
    dsimp [segMat]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP0_row i, hPpi_row i]
    ring
  -- 4. Column sums = 1
  have hcol : ∀ j, ∑ i : Fin (m + 1), segMat d0 d π t i j = 1 := by
    intro j
    have : ∀ i, segMat d0 d π t i j = segMat d0 d π t j i := fun i => hsymm i j
    simp_rw [this]; exact hrow j
  -- 5. (H1): entry upper bound ≤ 64 / n
  have hH1 : ∀ i j, segMat d0 d π t i j ≤ 64 / n := by
    intro i j
    dsimp [segMat]
    have h0 := le_of_lt (scaledMatrix_lt_64_div_n hm1 1 hd0 i j)
    have h1 := le_of_lt (scaledMatrix_lt_64_div_n hm1 π hd i j)
    have hm0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 - t by linarith)
    have hm1' := mul_le_mul_of_nonneg_left h1 ht0
    linarith
  -- 6. (H2): column TV ≤ 251 / 256
  have hH2 : ∀ j k, colTV (segMat d0 d π t) j k ≤ 251 / 256 := by
    intro j k
    unfold colTV
    have hP0_tv := dobrushin_P0_le hm3 hd0 j k
    unfold colTV at hP0_tv
    have htri : ∑ i : Fin (m + 1), |segMat d0 d π t i j - segMat d0 d π t i k| ≤
        (∑ i, |scaledMatrix (T0 m) d0 i j - scaledMatrix (T0 m) d0 i k|) +
        (∑ i, |matDiff d0 d π i j|) + (∑ i, |matDiff d0 d π i k|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      have heq : segMat d0 d π t i j - segMat d0 d π t i k =
          (scaledMatrix (T0 m) d0 i j - scaledMatrix (T0 m) d0 i k) +
          t * matDiff d0 d π i j + (-t * matDiff d0 d π i k) := by
        rw [segMat_eq_add, segMat_eq_add]; ring
      rw [heq]
      have h1 : |t * matDiff d0 d π i j| ≤ |matDiff d0 d π i j| := by
        rw [abs_mul, abs_of_nonneg ht0]
        have := mul_le_mul_of_nonneg_right ht1 (abs_nonneg (matDiff d0 d π i j))
        linarith
      have h2 : |-t * matDiff d0 d π i k| ≤ |matDiff d0 d π i k| := by
        rw [abs_mul, abs_neg, abs_of_nonneg ht0]
        have := mul_le_mul_of_nonneg_right ht1 (abs_nonneg (matDiff d0 d π i k))
        linarith
      have h3a := abs_add_le
        ((scaledMatrix (T0 m) d0 i j - scaledMatrix (T0 m) d0 i k) + t * matDiff d0 d π i j)
        (-t * matDiff d0 d π i k)
      have h3b := abs_add_le
        (scaledMatrix (T0 m) d0 i j - scaledMatrix (T0 m) d0 i k)
        (t * matDiff d0 d π i j)
      linarith
    linarith [hX_col1 j, hX_col1 k]
  -- 7. (H3): row lower-bound density ≥ 7n / 10
  have hH3 : ∀ i : Fin (m + 1),
      7 * (m + 1) ≤ 10 * (Finset.univ.filter (fun j : Fin (m + 1) => 1 / (64 * n) ≤ segMat d0 d π t i j)).card := by
    intro i
    let S_good := Finset.univ.filter (fun j : Fin (m + 1) => 1 / (64 * n) ≤ segMat d0 d π t i j)
    let S_near := Finset.univ.filter (fun j : Fin (m + 1) => 8 * natDist i.1 j.1 < m + 1)
    let S_bad := Finset.univ.filter (fun j : Fin (m + 1) => 1 / (64 * n) < |matDiff d0 d π i j|)
    have hcover : (Finset.univ : Finset (Fin (m + 1))) ⊆ S_good ∪ (S_near ∪ S_bad) := by
      intro j _
      by_cases hnear : 8 * natDist i.1 j.1 < m + 1
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        simp only [S_near, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnear
      · by_cases hbad : 1 / (64 * n) < |matDiff d0 d π i j|
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbad
        · apply Finset.mem_union_left
          simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
          push Not at hnear hbad
          have hne : i ≠ j := by
            intro heq; subst heq; simp [natDist] at hnear
          have hT0_ge : n / 8 ≤ T0 m i j := by
            rw [T0_apply, if_neg hne]
            have hR : n ≤ 8 * (natDist i.1 j.1 : ℝ) := by dsimp [n]; exact_mod_cast hnear
            linarith
          have hd_lb : ∀ k : Fin (m + 1), 1 / (2 * n) ≤ d0 k := by
            intro k
            have hk := d_ge_inv_two_m hm1 1 hd0 k
            have hm_le_n : (2 * (m : ℝ)) ≤ 2 * n := by dsimp [n]; push_cast; linarith
            have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
            have hinv : (2 * n)⁻¹ ≤ (2 * (m : ℝ))⁻¹ := inv_anti₀ h2m_pos hm_le_n
            rw [one_div]; exact le_trans hinv hk
          have hP0_ge : 1 / (32 * n) ≤ scaledMatrix (T0 m) d0 i j := by
            dsimp [scaledMatrix]
            have h1 := mul_le_mul (hd_lb i) hT0_ge (by positivity) (le_of_lt (hd0.1 i))
            have h2 := mul_le_mul h1 (hd_lb j) (by positivity)
              (mul_nonneg (le_of_lt (hd0.1 i)) (le_trans (by positivity : (0 : ℝ) ≤ n / 8) hT0_ge))
            calc 1 / (32 * n) = (1 / (2 * n)) * (n / 8) * (1 / (2 * n)) := by
                  field_simp [ne_of_gt hn_pos]; ring
              _ ≤ d0 i * T0 m i j * d0 j := h2
          have htX : -(1 / (64 * n)) ≤ t * matDiff d0 d π i j := by
            have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (matDiff d0 d π i j)) ht0
            have h2 := mul_le_mul_of_nonneg_left hbad ht0
            have h3 := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ 1 / (64 * n) by positivity)
            linarith
          have hsub_n : 1 / (32 * n) - 1 / (64 * n) = 1 / (64 * n) := by
            field_simp [ne_of_gt hn_pos]; ring
          rw [segMat_eq_add]; linarith
    have hnear_card : S_near.card ≤ 2 * (m / 8) + 1 := by
      have hle : S_near.card ≤ (Finset.range (2 * (m / 8) + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (m + 1) => j.1 + m / 8 - i.1) ?_ ?_
        · intro j hj
          have hlt : 8 * natDist i.1 j.1 < m + 1 := (Finset.mem_filter.mp hj).2
          unfold natDist at hlt
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a ha b hb heq
          have ha' : 8 * natDist i.1 a.1 < m + 1 := (Finset.mem_filter.mp ha).2
          have hb' : 8 * natDist i.1 b.1 < m + 1 := (Finset.mem_filter.mp hb).2
          unfold natDist at ha' hb'
          dsimp only at heq
          exact Fin.ext (by omega)
      simpa using hle
    have hbad_card : 64 * S_bad.card ≤ m + 1 := by
      have hmarkov : (S_bad.card : ℝ) * (1 / (64 * n)) ≤ 1 / 4096 := by
        calc (S_bad.card : ℝ) * (1 / (64 * n))
            = ∑ _j ∈ S_bad, (1 / (64 * n)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ S_bad, |matDiff d0 d π i j| :=
              Finset.sum_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2)
          _ ≤ ∑ j : Fin (m + 1), |matDiff d0 d π i j| :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
          _ = ∑ j : Fin (m + 1), |matDiff d0 d π j i| :=
              Finset.sum_congr rfl (fun j _ => by rw [matDiff_symm])
          _ ≤ 1 / 4096 := hX_col1 i
      have hR : 64 * (S_bad.card : ℝ) ≤ n := by
        have hmul := mul_le_mul_of_nonneg_right hmarkov (show (0 : ℝ) ≤ 64 * 64 * n by positivity)
        have hlhs : (S_bad.card : ℝ) * (1 / (64 * n)) * (64 * 64 * n) = 64 * (S_bad.card : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        have hrhs : (1 / 4096 : ℝ) * (64 * 64 * n) = n := by ring
        linarith
      dsimp [n] at hR; exact_mod_cast hR
    have htot : m + 1 ≤ S_good.card + S_near.card + S_bad.card := by
      calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
        _ ≤ (S_good ∪ (S_near ∪ S_bad)).card := Finset.card_le_card hcover
        _ ≤ S_good.card + (S_near ∪ S_bad).card := Finset.card_union_le _ _
        _ ≤ S_good.card + (S_near.card + S_bad.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = S_good.card + S_near.card + S_bad.card := by omega
    change 7 * (m + 1) ≤ 10 * S_good.card
    unfold N0_threshold at hm
    omega
  exact ⟨hpos, hsymm, hrow, hcol, hH1, hH2, hH3⟩

/-- **Lemma 5.2(vi)**: Quadratic-error capacity ratio lower bound
`log (cap (T(π)) / cap (T₀)) ≥ ∑_{i,j} E_{i,j} - 2^29 * Δ / (n^(2/3) * n^2)`. -/
theorem lemma_5_2_vi {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let Δ : ℝ := (quadDisp π : ℝ)
    let b : ℝ := cbrtR n
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j) - 2 ^ 29 * Δ / (b ^ 2 * n ^ 2) ≤
      Real.log (cap (toeplitzMatrix π) / cap (T0 m)) := by
  intro n Δ b
  obtain ⟨d, hd⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm π) (toeplitzMatrix_pos π)
  have hroots := regime2_root_bounds hm π hΔ1 hΔ2
  rcases hroots with ⟨hb_ge, hq_ge, ha_le, _, _, _⟩
  let a : ℝ := cbrtR Δ
  have hn_pos : 0 < n := by positivity
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℤ) < quadDisp π := by omega
    dsimp [Δ]; exact_mod_cast this
  have ha_nn : 0 ≤ a := cbrtR_nonneg (le_of_lt hΔ_pos)
  have ha3 : a ^ 3 = Δ := cbrtR_cube (le_of_lt hΔ_pos)
  have hb3 : b ^ 3 = n := cbrtR_cube (le_of_lt hn_pos)
  have hb_pos : 0 < b := cbrtR_pos hn_pos
  have h52ii := lemma_5_2_ii hm π hΔ1 hΔ2 hd0
  rcases h52ii with ⟨_, _, heps_l2⟩
  have h52iii := lemma_5_2_iii hm π hΔ1 hΔ2 hd0 hd
  rcases h52iii with ⟨_, _, hv_l2⟩
  let v := logRatio d0 d
  let Pt := scaledMatrix (toeplitzMatrix π) d0
  have hPt_eq : ∀ i j, Pt i j = scaledMatrix (T0 m) d0 i j + pertE d0 π i j := fun i j => by
    dsimp [Pt, scaledMatrix, pertE]; ring
  have hPt_pos : ∀ i j, 0 < Pt i j := fun i j =>
    mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos π i j)) (hd0.1 j)
  have hPt_symm : ∀ i j, Pt i j = Pt j i := fun i j => by
    dsimp [Pt, scaledMatrix]; rw [toeplitzMatrix_symm]; ring
  have hPt_row : ∀ i, ∑ j : Fin (m + 1), Pt i j = 1 + rowPert d0 π i := fun i => by
    simp_rw [hPt_eq, Finset.sum_add_distrib]
    have hP0_row : ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := by
      dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
    rw [hP0_row]; rfl
  -- Step 1: log (cap T(π) / cap T₀) = -2 * ∑ i, v i
  have hlog_eq : Real.log (cap (toeplitzMatrix π) / cap (T0 m)) = -2 * ∑ i : Fin (m + 1), v i := by
    rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd,
      cap_eq_prod_inv_sq (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0]
    have hdiv : (∏ i : Fin (m + 1), (d i ^ 2)⁻¹) / (∏ i : Fin (m + 1), (d0 i ^ 2)⁻¹) =
        Real.exp (-2 * ∑ i : Fin (m + 1), v i) := by
      rw [← Finset.prod_div_distrib, Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl; intro i _
      have hexp : Real.exp (-2 * v i) = ((d i / d0 i) ^ 2)⁻¹ := by
        have h1 : -2 * v i = -((2 : ℕ) * v i) := by push_cast; ring
        rw [h1, Real.exp_neg, Real.exp_nat_mul]
        dsimp [v, logRatio]
        rw [Real.exp_log (div_pos (hd.1 i) (hd0.1 i))]
      rw [hexp, div_pow, inv_div]
      field_simp [ne_of_gt (hd.1 i), ne_of_gt (hd0.1 i)]
    rw [hdiv, Real.log_exp]
  -- Step 2: 1 + v_i + v_j ≤ exp(v_i + v_j) summed with Pt_{i,j} gives
  --         (∑_{i,j} E_{i,j}) + 2 ∑ v_i * ε_i ≤ -2 ∑ v_i
  have hineq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j) +
      2 * ∑ i : Fin (m + 1), v i * rowPert d0 π i ≤ -2 * ∑ i : Fin (m + 1), v i := by
    have hpt : ∀ i j : Fin (m + 1), (1 + v i + v j) * Pt i j ≤ scaledMatrix (toeplitzMatrix π) d i j := by
      intro i j
      have hexp : Real.exp (v i + v j) * Pt i j = scaledMatrix (toeplitzMatrix π) d i j := by
        dsimp [v, logRatio, Pt, scaledMatrix]
        rw [Real.exp_add, Real.exp_log (div_pos (hd.1 i) (hd0.1 i)),
          Real.exp_log (div_pos (hd.1 j) (hd0.1 j))]
        field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 j)]
      rw [← hexp]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (v i + v j)]) (le_of_lt (hPt_pos i j))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt i j))
    have hrhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), scaledMatrix (toeplitzMatrix π) d i j = n := by
      have hrow : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (toeplitzMatrix π) d i j = 1 := fun i => by
        dsimp [scaledMatrix]; have h := hd.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      simp [hrow, n]
    have hlhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (1 + v i + v j) * Pt i j =
        n + (∑ i, ∑ j, pertE d0 π i j) + 2 * (∑ i, v i) + 2 * (∑ i, v i * rowPert d0 π i) := by
      have hsp : ∀ i j, (1 + v i + v j) * Pt i j = Pt i j + v i * Pt i j + v j * Pt i j :=
        fun i j => by ring
      simp_rw [hsp, Finset.sum_add_distrib]
      have hA : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Pt i j = n + ∑ i, ∑ j, pertE d0 π i j := by
        simp_rw [hPt_eq, Finset.sum_add_distrib]
        have hP0 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = n := by
          have hrow : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (T0 m) d0 i j = 1 := fun i => by
            dsimp [scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
          simp [hrow, n]
        rw [hP0]
      have hB : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * Pt i j =
          (∑ i, v i) + ∑ i, v i * rowPert d0 π i := by
        have : ∀ i, ∑ j : Fin (m + 1), v i * Pt i j = v i + v i * rowPert d0 π i := fun i => by
          rw [← Finset.mul_sum, hPt_row i]; ring
        simp_rw [this, Finset.sum_add_distrib]
      have hC : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v j * Pt i j =
          (∑ j, v j) + ∑ j, v j * rowPert d0 π j := by
        rw [Finset.sum_comm]
        have : ∀ j, ∑ i : Fin (m + 1), v j * Pt i j = v j + v j * rowPert d0 π j := fun j => by
          have hsym : ∀ i, v j * Pt i j = v j * Pt j i := fun i => by rw [hPt_symm]
          simp_rw [hsym, ← Finset.mul_sum, hPt_row j]; ring
        simp_rw [this, Finset.sum_add_distrib]
      rw [hA, hB, hC]; ring
    linarith
  -- Step 3: Cauchy–Schwarz on |2 ∑ v_i * ε_i| ≤ 2^29 * Δ / (b^2 * n^2)
  have hcs_err : |2 * ∑ i : Fin (m + 1), v i * rowPert d0 π i| ≤ 2 ^ 29 * Δ / (b ^ 2 * n ^ 2) := by
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun i => |rowPert d0 π i|)
    have habs : |∑ i : Fin (m + 1), v i * rowPert d0 π i| ≤
        Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, (rowPert d0 π i) ^ 2) := by
      have h1 : |∑ i, v i * rowPert d0 π i| ≤ ∑ i, |v i| * |rowPert d0 π i| := by
        calc |∑ i, v i * rowPert d0 π i| ≤ ∑ i, |v i * rowPert d0 π i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |v i| * |rowPert d0 π i| := Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      have h2 : ∑ i, |v i| ^ 2 = ∑ i, v i ^ 2 := Finset.sum_congr rfl (fun i _ => sq_abs _)
      have h3 : ∑ i, |rowPert d0 π i| ^ 2 = ∑ i, (rowPert d0 π i) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => sq_abs _)
      rw [h2, h3] at hcs
      exact le_trans h1 hcs
    have hprod_sq : (∑ i, v i ^ 2) * (∑ i, (rowPert d0 π i) ^ 2) ≤ (2 ^ 24 * a ^ 5 / n ^ 4) ^ 2 := by
      calc (∑ i, v i ^ 2) * (∑ i, (rowPert d0 π i) ^ 2)
          ≤ ((2 ^ 15) ^ 2 * a ^ 5 / n ^ 4) * (512 ^ 2 * a ^ 5 / n ^ 4) :=
            mul_le_mul hv_l2 heps_l2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        _ = (2 ^ 24 * a ^ 5 / n ^ 4) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, (rowPert d0 π i) ^ 2) ≤
        2 ^ 24 * a ^ 5 / n ^ 4 := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Real.sqrt_le_left (by positivity)]
      exact hprod_sq
    have ha5_bound : a ^ 5 / n ^ 4 ≤ 9 * Δ / (b ^ 2 * n ^ 2) := by
      have ha5 : a ^ 5 = a ^ 2 * Δ := by rw [← ha3]; ring
      have ha2 : a ^ 2 ≤ (3 * b ^ 2) ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
      rw [ha5, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : a ^ 2 * Δ * (b ^ 2 * n ^ 2) ≤ (3 * b ^ 2) ^ 2 * Δ * (b ^ 2 * n ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 (le_of_lt hΔ_pos)) (by positivity)
      have h2 : (3 * b ^ 2) ^ 2 * Δ * (b ^ 2 * n ^ 2) = 9 * Δ * n ^ 4 := by
        rw [← hb3]; ring
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑ i, v i * rowPert d0 π i|
        ≤ 2 * (2 ^ 24 * a ^ 5 / n ^ 4) := by linarith
      _ = 2 ^ 25 * (a ^ 5 / n ^ 4) := by ring
      _ ≤ 2 ^ 25 * (9 * Δ / (b ^ 2 * n ^ 2)) := mul_le_mul_of_nonneg_left ha5_bound (by positivity)
      _ ≤ 2 ^ 29 * Δ / (b ^ 2 * n ^ 2) := by
          have : 2 ^ 25 * (9 * Δ / (b ^ 2 * n ^ 2)) = (9 * 2 ^ 25) * (Δ / (b ^ 2 * n ^ 2)) := by ring
          rw [this, show 2 ^ 29 * Δ / (b ^ 2 * n ^ 2) = 2 ^ 29 * (Δ / (b ^ 2 * n ^ 2)) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [hlog_eq]
  linarith [neg_abs_le (2 * ∑ i : Fin (m + 1), v i * rowPert d0 π i)]

end ToeplitzPerm
