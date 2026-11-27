import ToeplitzPerm.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Universal Sinkhorn Scaling Bounds and Dobrushin Contraction

We formalize Section 2 of the paper with zero `sorry` and zero external axioms:
* `IsSinkhornScaling`, `scaledMatrix`, `IsDoublyStochastic`, `cap`.
* `cap_eq_prod_inv_sq`: exact formula `cap(A) = ∏ i, (d i ^ 2)⁻¹` via weighted AM–GM.
* `permanent_eq_cap_mul_permanent_scaled`: `perm(A) = (∏ i, (d i ^ 2)⁻¹) * perm(P)`.
* `sum_d_le_two`: universal discrete bathtub bound `∑ j, d j ≤ 2` via 5-line layer-cake counting.
* `d_ge_inv_two_m`, `d_lt_eight_div_n`, `scaledMatrix_lt_64_div_n`.
* `d0_strict_unimodal`, `d0_lipschitz`: unimodality and `128 / n^2` smoothness of `d₀`.
* `dobrushin_P0_le`: Dobrushin contraction `θ(P₀) ≤ 125 / 128` for `n = m + 1 ≥ 4`.
* `log_cap_ge_dual`: exact certified AM–GM Sinkhorn dual lower bound used for `n ≤ 13`.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- `d` is a positive symmetric Sinkhorn scaling vector of `A` if `d i > 0` and `d i * (A d)_i = 1`. -/
def IsSinkhornScaling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i, d i * ∑ j : Fin n, A i j * d j = 1)

/-- The scaled matrix `P_{i, j} = d_i * A_{i, j} * d_j`. -/
def scaledMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d i * A i j * d j

/-- A matrix `P` is doubly stochastic if entries are nonnegative and all row/column sums equal `1`. -/
def IsDoublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin n, P i j = 1) ∧ (∀ j, ∑ i : Fin n, P i j = 1)

lemma isDoublyStochastic_scaledMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hnn : ∀ i j, 0 ≤ A i j) (hd : IsSinkhornScaling A d) :
    IsDoublyStochastic (scaledMatrix A d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold scaledMatrix
    exact mul_nonneg (mul_nonneg (le_of_lt (hd.1 i)) (hnn i j)) (le_of_lt (hd.1 j))
  · intro i
    unfold scaledMatrix
    have h1 : ∑ j : Fin n, d i * A i j * d j = d i * ∑ j : Fin n, A i j * d j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, hd.2 i]
  · intro j
    unfold scaledMatrix
    have h1 : ∑ i : Fin n, d i * A i j * d j = d j * ∑ i : Fin n, A j i * d i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hsym i j]; ring
    rw [h1, hd.2 j]

/-- Capacity objective `Φ(A, v) = (∏_i (A v)_i) / (∏_i v_i)`. -/
noncomputable def capObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ∑ j : Fin n, A i j * v j) / (∏ i : Fin n, v i)

/-- Gurvits' capacity `cap(A) = inf_{v > 0} (∏_i (A v)_i) / (∏_i v_i)`. -/
noncomputable def cap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { y : ℝ | ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ y = capObj A v }

/-- Certified AM–GM dual lower bound: for ANY doubly stochastic `Q` with `Q i j > 0` (or `≥ 0`)
and any positive matrix `A` and positive vector `v`,
`∑_{i, j} Q_{i,j} * log(A_{i,j} / Q_{i,j}) ≤ log(capObj A v)`. -/
theorem log_capObj_ge_dual {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) (hQpos : ∀ i j, 0 < Q i j)
    (hQds : IsDoublyStochastic Q) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    ∑ i : Fin n, ∑ j : Fin n, Q i j * Real.log (A i j / Q i j) ≤ Real.log (capObj A v) := by
  have hrow_pos : ∀ i : Fin n, 0 < ∑ j : Fin n, A i j * v j := by
    intro i
    by_cases hn : n = 0
    · subst hn; exact i.elim0
    · haveI : Nonempty (Fin n) := ⟨i⟩
      exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hv j)) Finset.univ_nonempty
  have hprod_num : 0 < ∏ i : Fin n, ∑ j : Fin n, A i j * v j :=
    Finset.prod_pos (fun i _ => hrow_pos i)
  have hprod_den : 0 < ∏ i : Fin n, v i := Finset.prod_pos (fun i _ => hv i)
  unfold capObj
  rw [Real.log_div (ne_of_gt hprod_num) (ne_of_gt hprod_den),
    Real.log_prod (fun i _ => ne_of_gt (hrow_pos i)),
    Real.log_prod (fun i _ => ne_of_gt (hv i))]
  -- For each row i, apply weighted AM–GM to Q i j and (A i j * v j / Q i j)
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Q i j * Real.log (A i j * v j / Q i j) ≤
        Real.log (∑ j : Fin n, A i j * v j) := by
    intro i
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j => Q i j)
      (fun j => A i j * v j / Q i j) (fun j _ => hQds.1 i j) (hQds.2.1 i)
      (fun j _ => le_of_lt (div_pos (mul_pos (hA i j) (hv j)) (hQpos i j)))
    have hsum_eq : ∑ j : Fin n, Q i j * (A i j * v j / Q i j) = ∑ j : Fin n, A i j * v j := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp [ne_of_gt (hQpos i j)]
    rw [hsum_eq] at hamgm
    have hprod_pos : 0 < ∏ j : Fin n, (A i j * v j / Q i j) ^ Q i j :=
      Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos
        (div_pos (mul_pos (hA i j) (hv j)) (hQpos i j)) _)
    have hlog := Real.log_le_log hprod_pos hamgm
    rw [Real.log_prod (fun j _ => ne_of_gt (Real.rpow_pos_of_pos
      (div_pos (mul_pos (hA i j) (hv j)) (hQpos i j)) _))] at hlog
    refine le_trans (le_of_eq ?_) hlog
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.log_rpow (div_pos (mul_pos (hA i j) (hv j)) (hQpos i j))]
  have hsum_rows : ∑ i : Fin n, ∑ j : Fin n, Q i j * Real.log (A i j * v j / Q i j) ≤
      ∑ i : Fin n, Real.log (∑ j : Fin n, A i j * v j) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, Q i j * Real.log (A i j * v j / Q i j) =
      (∑ i : Fin n, ∑ j : Fin n, Q i j * Real.log (A i j / Q i j)) +
        ∑ j : Fin n, Real.log (v j) := by
    have h1 : ∀ i j : Fin n,
        Q i j * Real.log (A i j * v j / Q i j) =
          Q i j * Real.log (A i j / Q i j) + Q i j * Real.log (v j) := by
      intro i j
      have hdiv : A i j * v j / Q i j = (A i j / Q i j) * v j := by ring
      rw [hdiv, Real.log_mul (ne_of_gt (div_pos (hA i j) (hQpos i j))) (ne_of_gt (hv j))]
      ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hQds.2.2 j, one_mul]
  linarith

/-- For any symmetric positive matrix `A` with Sinkhorn scaling `d`, `capObj A v ≥ ∏ i, (d i ^ 2)⁻¹`. -/
theorem prod_inv_sq_le_capObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 < A i j) (hd : IsSinkhornScaling A d)
    {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    (∏ i : Fin n, (d i ^ 2)⁻¹) ≤ capObj A v := by
  set P := scaledMatrix A d
  have hPpos : ∀ i j, 0 < P i j := fun i j =>
    mul_pos (mul_pos (hd.1 i) (hA i j)) (hd.1 j)
  have hPds : IsDoublyStochastic P :=
    isDoublyStochastic_scaledMatrix hsym (fun i j => le_of_lt (hA i j)) hd
  have hdual := log_capObj_ge_dual hA hPpos hPds hv
  have hdual_val : ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log (A i j / P i j) =
      Real.log (∏ i : Fin n, (d i ^ 2)⁻¹) := by
    have hterm : ∀ i j : Fin n,
        P i j * Real.log (A i j / P i j) =
          -(P i j * Real.log (d i)) + -(P i j * Real.log (d j)) := by
      intro i j
      have hdiv : A i j / P i j = (d i * d j)⁻¹ := by
        unfold P scaledMatrix
        field_simp [ne_of_gt (hd.1 i), ne_of_gt (hd.1 j), ne_of_gt (hA i j)]
      rw [hdiv, Real.log_inv, Real.log_mul (ne_of_gt (hd.1 i)) (ne_of_gt (hd.1 j))]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hs1 : ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log (d i) = ∑ i : Fin n, Real.log (d i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_mul, hPds.2.1 i, one_mul]
    have hs2 : ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log (d j) = ∑ j : Fin n, Real.log (d j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul, hPds.2.2 j, one_mul]
    rw [hs1, hs2]
    rw [Real.log_prod (fun i _ => ne_of_gt (inv_pos.mpr (sq_pos_of_pos (hd.1 i))))]
    have hlog2 : ∀ i : Fin n, Real.log ((d i ^ 2)⁻¹) = -(2 * Real.log (d i)) := by
      intro i; rw [Real.log_inv, Real.log_pow]; ring
    simp_rw [hlog2, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hdual_val] at hdual
  have hlhs_pos : 0 < ∏ i : Fin n, (d i ^ 2)⁻¹ :=
    Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd.1 i)))
  have hrhs_pos : 0 < capObj A v := by
    unfold capObj
    apply div_pos
    · apply Finset.prod_pos; intro i _
      by_cases hn : n = 0
      · subst hn; exact i.elim0
      · exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hv j)) ⟨i, Finset.mem_univ i⟩
    · exact Finset.prod_pos (fun i _ => hv i)
  exact (Real.log_le_log_iff hlhs_pos hrhs_pos).mp hdual

/-- At the Sinkhorn scaling `v = d`, `capObj A d = ∏ i, (d i ^ 2)⁻¹`. -/
lemma capObj_eq_prod_inv_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : IsSinkhornScaling A d) :
    capObj A d = ∏ i : Fin n, (d i ^ 2)⁻¹ := by
  unfold capObj
  have hsum : ∀ i : Fin n, ∑ j : Fin n, A i j * d j = (d i)⁻¹ := by
    intro i
    have h := hd.2 i
    field_simp [ne_of_gt (hd.1 i)] at h ⊢
    linarith
  simp_rw [hsum]
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [ne_of_gt (hd.1 i)]

/-- Exact capacity formula: `cap A = ∏ i, (d i ^ 2)⁻¹`. -/
theorem cap_eq_prod_inv_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hsym : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 < A i j) (hd : IsSinkhornScaling A d) :
    cap A = ∏ i : Fin n, (d i ^ 2)⁻¹ := by
  unfold cap
  apply le_antisymm
  · apply csInf_le
    · refine ⟨∏ i : Fin n, (d i ^ 2)⁻¹, ?_⟩
      rintro y ⟨v, hv, rfl⟩
      exact prod_inv_sq_le_capObj hsym hA hd hv
    · exact ⟨d, hd.1, (capObj_eq_prod_inv_sq hd).symm⟩
  · apply le_csInf
    · exact ⟨capObj A d, d, hd.1, rfl⟩
    · rintro y ⟨v, hv, rfl⟩
      exact prod_inv_sq_le_capObj hsym hA hd hv

/-- Permanent factorization under symmetric diagonal scaling:
`perm(A) = (∏ i, (d i ^ 2)⁻¹) * perm(scaledMatrix A d)`. -/
theorem permanent_eq_prod_inv_sq_mul_scaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    A.permanent = (∏ i : Fin n, (d i ^ 2)⁻¹) * (scaledMatrix A d).permanent := by
  unfold Matrix.permanent scaledMatrix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod : ∏ i : Fin n, d (σ i) * A (σ i) i * d i =
      (∏ i : Fin n, d i ^ 2) * ∏ i : Fin n, A (σ i) i := by
    have h1 : ∏ i : Fin n, (d (σ i) * A (σ i) i * d i) =
        (∏ i : Fin n, d (σ i)) * (∏ i : Fin n, d i) * ∏ i : Fin n, A (σ i) i := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib]
      ring
    have hperm : ∏ i : Fin n, d (σ i) = ∏ i : Fin n, d i :=
      Equiv.prod_comp σ d
    rw [h1, hperm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl; intro i _; ring
  rw [hprod, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hcancel : ∏ i : Fin n, (d i ^ 2)⁻¹ * d i ^ 2 = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact inv_mul_cancel₀ (pow_ne_zero 2 (hd i))
  rw [hcancel, one_mul]

/-- Counting lemma: in any row `i` of `T(π)`, at most `1 + 2 * v` entries are `≤ v` (for `v ≥ 1`). -/
lemma card_toeplitz_row_le {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin (m + 1)) (v : ℕ) :
    (Finset.univ.filter (fun j : Fin (m + 1) => toeplitzMatrix π i j ≤ (v : ℝ))).card ≤
      1 + 2 * v := by
  -- Every j ≠ i with T(π)_{i, j} ≤ v has (π (distIdx h)).1 < v, so distIdx h ∈ π⁻¹({0..v-1}),
  -- and each distance d has at most 2 solutions j = i ± (d + 1).
  set S := Finset.univ.filter (fun j : Fin (m + 1) => toeplitzMatrix π i j ≤ (v : ℝ))
  set S_off := S.erase i
  have hS : S.card ≤ 1 + S_off.card := by
    by_cases hi : i ∈ S
    · have : S_off.card = S.card - 1 := Finset.card_erase_of_mem hi
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
      omega
    · have : S_off = S := Finset.erase_eq_of_notMem hi
      rw [this]; omega
  suffices h_off : S_off.card ≤ 2 * v by omega
  -- Split S_off into j < i and j > i
  set S_L := S_off.filter (fun j : Fin (m + 1) => j.1 < i.1)
  set S_R := S_off.filter (fun j : Fin (m + 1) => i.1 < j.1)
  have hpart : S_off = S_L ∪ S_R := by
    ext j
    simp only [S_off, S_L, S_R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hmem⟩
      have hv : j.1 ≠ i.1 := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hv with h | h
      · exact Or.inl ⟨⟨hne, hmem⟩, h⟩
      · exact Or.inr ⟨⟨hne, hmem⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard_L : S_L.card ≤ v := by
    -- Inject S_L into Finset.range v via j ↦ (π (distIdx h)).1
    let f : Fin (m + 1) → ℕ := fun j =>
      if h : i = j then 0 else (π (distIdx h)).1
    have hmaps : ∀ j ∈ S_L, f j ∈ Finset.range v := by
      intro j hj
      simp only [S_L, S_off, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and] at hj
      have hne : i ≠ j := Ne.symm hj.1.1
      have hle : toeplitzMatrix π i j ≤ (v : ℝ) := hj.1.2
      unfold toeplitzMatrix at hle
      rw [dif_neg hne] at hle
      have hnat : (π (distIdx hne)).1 + 1 ≤ v := by exact_mod_cast hle
      simp only [f, dif_neg hne, Finset.mem_range]
      omega
    have hinj : Set.InjOn f S_L := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [S_L, S_off, Finset.mem_filter, Finset.mem_erase] at ha hb
      have hnea : i ≠ a := Ne.symm ha.1.1
      have hneb : i ≠ b := Ne.symm hb.1.1
      simp only [f, dif_neg hnea, dif_neg hneb] at hab
      have hdist : distIdx hnea = distIdx hneb := π.injective (Fin.ext hab)
      have hv := congrArg Fin.val hdist
      simp only [distIdx, natDist] at hv
      have ha_lt : a.1 < i.1 := ha.2
      have hb_lt : b.1 < i.1 := hb.2
      exact Fin.ext (by omega)
    calc S_L.card = (S_L.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range v).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = v := Finset.card_range v
  have hcard_R : S_R.card ≤ v := by
    let f : Fin (m + 1) → ℕ := fun j =>
      if h : i = j then 0 else (π (distIdx h)).1
    have hmaps : ∀ j ∈ S_R, f j ∈ Finset.range v := by
      intro j hj
      simp only [S_R, S_off, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and] at hj
      have hne : i ≠ j := Ne.symm hj.1.1
      have hle : toeplitzMatrix π i j ≤ (v : ℝ) := hj.1.2
      unfold toeplitzMatrix at hle
      rw [dif_neg hne] at hle
      have hnat : (π (distIdx hne)).1 + 1 ≤ v := by exact_mod_cast hle
      simp only [f, dif_neg hne, Finset.mem_range]
      omega
    have hinj : Set.InjOn f S_R := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [S_R, S_off, Finset.mem_filter, Finset.mem_erase] at ha hb
      have hnea : i ≠ a := Ne.symm ha.1.1
      have hneb : i ≠ b := Ne.symm hb.1.1
      simp only [f, dif_neg hnea, dif_neg hneb] at hab
      have hdist : distIdx hnea = distIdx hneb := π.injective (Fin.ext hab)
      have hv := congrArg Fin.val hdist
      simp only [distIdx, natDist] at hv
      have ha_gt : i.1 < a.1 := ha.2
      have hb_gt : i.1 < b.1 := hb.2
      exact Fin.ext (by omega)
    calc S_R.card = (S_R.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range v).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = v := Finset.card_range v
  calc S_off.card = (S_L ∪ S_R).card := by rw [hpart]
    _ ≤ S_L.card + S_R.card := Finset.card_union_le S_L S_R
    _ ≤ v + v := add_le_add hcard_L hcard_R
    _ = 2 * v := by omega

/-- Lemma 2.1(ii) (Universal Discrete Bathtub Bound):
For every `m ≥ 1`, every `π : Equiv.Perm (Fin m)`, and every symmetric Sinkhorn scaling `d`
of `T(π)`, we have `∑ j, d j ≤ 2`. -/
theorem sum_d_le_two {m : ℕ} (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    ∑ j : Fin (m + 1), d j ≤ 2 := by
  -- Pick i₁ maximizing d
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  set M := d i₁
  set S := ∑ j : Fin (m + 1), d j
  have hM_pos : 0 < M := hd.1 i₁
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hd.1 j) Finset.univ_nonempty
  -- Layer-cake lower bound for EVERY K : ℕ: ∑_j T(π)_{i₁, j} * d_j ≥ (K + 1) * S - K * (K + 2) * M
  have hlayer : ∀ K : ℕ,
      ((K : ℝ) + 1) * S - (K : ℝ) * ((K : ℝ) + 2) * M ≤
        ∑ j : Fin (m + 1), toeplitzMatrix π i₁ j * d j := by
    intro K
    -- For every j, T_{i₁, j} is a positive integer ≥ 1, so T_{i₁, j} ≥ ∑_{v=0}^K 1_{v < T_{i₁, j}}
    have hpt : ∀ j : Fin (m + 1),
        (∑ v ∈ Finset.range (K + 1), if (v : ℝ) < toeplitzMatrix π i₁ j then d j else 0) ≤
          toeplitzMatrix π i₁ j * d j := by
      intro j
      -- Express toeplitzMatrix π i₁ j as a natural number t ≥ 1
      have hnat : ∃ t : ℕ, toeplitzMatrix π i₁ j = (t : ℝ) := by
        unfold toeplitzMatrix
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨(π (distIdx _)).1 + 1, by push_cast; rfl⟩
      rcases hnat with ⟨t, ht⟩
      rw [ht]
      have hsum : (∑ v ∈ Finset.range (K + 1), if (v : ℝ) < (t : ℝ) then d j else 0) =
          (((Finset.range (K + 1)).filter (fun v => v < t)).card : ℝ) * d j := by
        have hcond : ∀ v : ℕ, ((v : ℝ) < (t : ℝ)) ↔ (v < t) := fun v => Nat.cast_lt
        simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcard : ((Finset.range (K + 1)).filter (fun v => v < t)).card ≤ t := by
        calc ((Finset.range (K + 1)).filter (fun v => v < t)).card
            ≤ (Finset.range t).card := Finset.card_le_card (fun v hv => by
                simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; exact hv.2)
          _ = t := Finset.card_range t
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt (hd.1 j))
    have h1 : (∑ v ∈ Finset.range (K + 1),
          ∑ j : Fin (m + 1), if (v : ℝ) < toeplitzMatrix π i₁ j then d j else 0) ≤
        ∑ j : Fin (m + 1), toeplitzMatrix π i₁ j * d j := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => hpt j)
    -- Bound each level v = 0, 1, ..., K
    have h0 : ∑ j : Fin (m + 1), (if (0 : ℝ) < toeplitzMatrix π i₁ j then d j else 0) = S := by
      apply Finset.sum_congr rfl
      intro j _
      rw [if_pos (toeplitzMatrix_pos π i₁ j)]
    have hv_ge : ∀ v : ℕ,
        S - (1 + 2 * (v : ℝ)) * M ≤
          ∑ j : Fin (m + 1), if (v : ℝ) < toeplitzMatrix π i₁ j then d j else 0 := by
      intro v
      have hsplit : S =
          (∑ j : Fin (m + 1), if (v : ℝ) < toeplitzMatrix π i₁ j then d j else 0) +
          (∑ j : Fin (m + 1), if toeplitzMatrix π i₁ j ≤ (v : ℝ) then d j else 0) := by
        unfold S
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases h : (v : ℝ) < toeplitzMatrix π i₁ j
        · rw [if_pos h, if_neg (not_le.mpr h), add_zero]
        · rw [if_neg h, if_pos (not_lt.mp h), zero_add]
      have hle_sum : (∑ j : Fin (m + 1), if toeplitzMatrix π i₁ j ≤ (v : ℝ) then d j else 0) ≤
          (1 + 2 * (v : ℝ)) * M := by
        rw [← Finset.sum_filter]
        calc ∑ j ∈ Finset.univ.filter (fun j => toeplitzMatrix π i₁ j ≤ (v : ℝ)), d j
            ≤ ∑ _j ∈ Finset.univ.filter (fun j => toeplitzMatrix π i₁ j ≤ (v : ℝ)), M :=
              Finset.sum_le_sum (fun j _ => hi₁ j (Finset.mem_univ j))
          _ = ((Finset.univ.filter (fun j => toeplitzMatrix π i₁ j ≤ (v : ℝ))).card : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 + 2 * (v : ℝ)) * M := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hM_pos)
              have hc := card_toeplitz_row_le π i₁ v
              exact_mod_cast hc
      linarith
    have h2 : ((K : ℝ) + 1) * S - (K : ℝ) * ((K : ℝ) + 2) * M ≤
        ∑ v ∈ Finset.range (K + 1),
          ∑ j : Fin (m + 1), if (v : ℝ) < toeplitzMatrix π i₁ j then d j else 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, h0]
      have hsum_v : ∑ v ∈ Finset.range K, (S - (1 + 2 * ((v + 1 : ℕ) : ℝ)) * M) ≤
          ∑ v ∈ Finset.range K,
            ∑ j : Fin (m + 1), if ((v + 1 : ℕ) : ℝ) < toeplitzMatrix π i₁ j then d j else 0 :=
        Finset.sum_le_sum (fun v _ => hv_ge (v + 1))
      have hclosed : ∀ K' : ℕ, ∑ v ∈ Finset.range K', (S - (1 + 2 * ((v + 1 : ℕ) : ℝ)) * M) =
          (K' : ℝ) * S - (K' : ℝ) * ((K' : ℝ) + 2) * M := by
        intro K'
        induction K' with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr]
          push_cast; ring
      linarith [hclosed K]
    exact le_trans h2 h1
  -- Instantiate at K = ⌊S / (2 * M)⌋₊
  set K : ℕ := Nat.floor (S / (2 * M))
  have hK_le : (K : ℝ) ≤ S / (2 * M) := Nat.floor_le (le_of_lt (div_pos hS_pos (by positivity)))
  have hK_gt : S / (2 * M) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2KM_le : 2 * (K : ℝ) * M ≤ S := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp hK_le
    linarith
  have hS_lt : S < 2 * ((K : ℝ) + 1) * M := by
    have := (div_lt_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp hK_gt
    linarith
  have hquad : S ^ 2 ≤ 4 * M * (((K : ℝ) + 1) * S - (K : ℝ) * ((K : ℝ) + 2) * M) := by
    have hfac : 4 * M * (((K : ℝ) + 1) * S - (K : ℝ) * ((K : ℝ) + 2) * M) - S ^ 2 =
        (S - 2 * (K : ℝ) * M) * (2 * ((K : ℝ) + 2) * M - S) := by ring
    have hpos1 : 0 ≤ S - 2 * (K : ℝ) * M := by linarith
    have hpos2 : 0 ≤ 2 * ((K : ℝ) + 2) * M - S := by linarith
    nlinarith
  have hsink : M * ∑ j : Fin (m + 1), toeplitzMatrix π i₁ j * d j = 1 := hd.2 i₁
  have hlayerK := hlayer K
  have hS_sq : S ^ 2 ≤ 4 := by nlinarith
  nlinarith

/-- Lemma 2.1(iii) lower bound: `1 / (2 * m) ≤ d i` for all `m ≥ 1` and `i`. -/
theorem d_ge_inv_two_m {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) (i : Fin (m + 1)) :
    (2 * (m : ℝ))⁻¹ ≤ d i := by
  have hsum_le : ∑ j : Fin (m + 1), toeplitzMatrix π i j * d j ≤ (m : ℝ) * ∑ j : Fin (m + 1), d j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (toeplitzMatrix_le_m hm π i j) (le_of_lt (hd.1 j)))
  have hS := sum_d_le_two π hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m : ∑ j : Fin (m + 1), toeplitzMatrix π i j * d j ≤ 2 * (m : ℝ) := by nlinarith
  have h1 : 1 ≤ d i * (2 * (m : ℝ)) := by
    have hdi := hd.1 i
    have hsink := hd.2 i
    nlinarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- Lemma 2.1(iii) upper bound: `d i < 8 / (m + 1)` for all `m ≥ 1` and `i`. -/
theorem d_lt_eight_div_n {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) (i : Fin (m + 1)) :
    d i < 8 / ((m + 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hrow_sum : (2 * (m : ℝ))⁻¹ * rowSum π i ≤ ∑ j : Fin (m + 1), toeplitzMatrix π i j * d j := by
    unfold rowSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (d_ge_inv_two_m hm π hd j) (le_of_lt (toeplitzMatrix_pos π i j))
  have hr_gt : ((m + 1 : ℕ) : ℝ) ^ 2 / 4 < rowSum π i :=
    lt_of_lt_of_le (rowSum_id_gt_quarter_sq i) (rowSum_ge_rowSum_id π i)
  have hdi_pos : 0 < d i := hd.1 i
  have hinv_pos : (0 : ℝ) < (2 * (m : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  have hprod : d i * ((2 * (m : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 / 4)) < 1 := by
    have hlt : (2 * (m : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 / 4) <
        ∑ j : Fin (m + 1), toeplitzMatrix π i j * d j :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hr_gt hinv_pos) hrow_sum
    have := mul_lt_mul_of_pos_left hlt hdi_pos
    rwa [hd.2 i] at this
  have hmlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcoef : ((m + 1 : ℕ) : ℝ) / 8 < (2 * (m : ℝ))⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 / 4) := by
    rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfinal : d i * (((m + 1 : ℕ) : ℝ) / 8) < 1 :=
    lt_trans (mul_lt_mul_of_pos_left hcoef hdi_pos) hprod
  rw [lt_div_iff₀ hn_pos]
  linarith

/-- Lemma 2.1(iii) entry bound: `P(π)_{i, j} < 64 / (m + 1)` for all `m ≥ 1`. -/
theorem scaledMatrix_lt_64_div_n {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m))
    {d : Fin (m + 1) → ℝ} (hd : IsSinkhornScaling (toeplitzMatrix π) d) (i j : Fin (m + 1)) :
    scaledMatrix (toeplitzMatrix π) d i j < 64 / ((m + 1 : ℕ) : ℝ) := by
  unfold scaledMatrix
  have hdi := d_lt_eight_div_n hm π hd i
  have hdj := d_lt_eight_div_n hm π hd j
  have hT := toeplitzMatrix_le_m hm π i j
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hprod_d : d i * d j < (8 / ((m + 1 : ℕ) : ℝ)) * (8 / ((m + 1 : ℕ) : ℝ)) :=
    mul_lt_mul'' hdi hdj (le_of_lt (hd.1 i)) (le_of_lt (hd.1 j))
  calc d i * toeplitzMatrix π i j * d j
      = (d i * d j) * toeplitzMatrix π i j := by ring
    _ ≤ (d i * d j) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hT (le_of_lt (mul_pos (hd.1 i) (hd.1 j)))
    _ < ((8 / ((m + 1 : ℕ) : ℝ)) * (8 / ((m + 1 : ℕ) : ℝ))) * ((m + 1 : ℕ) : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        exact mul_lt_mul hprod_d (le_of_lt hmlt) hm_pos (by positivity)
    _ = 64 / ((m + 1 : ℕ) : ℝ) := by field_simp; ring

/-- Key adjacent-row identity for `T₀`:
`T₀ i j - T₀ (i+1) j` equals `-1` if `j < i`, `0` if `j ∈ {i, i+1}`, and `+1` if `j > i + 1`. -/
lemma T0_row_diff {m : ℕ} (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) (j : Fin (m + 1)) :
    T0 m i j - T0 m ⟨i.1 + 1, hi⟩ j =
      if j.1 < i.1 then -1 else if i.1 + 1 < j.1 then 1 else 0 := by
  rw [T0_apply, T0_apply]
  by_cases h1 : j.1 < i.1
  · have hne1 : i ≠ j := fun h => by subst h; omega
    have hne2 : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [if_neg hne1, if_neg hne2, if_pos h1]
    simp only [natDist]
    have ha : i.1 - j.1 + (j.1 - i.1) = i.1 - j.1 := by omega
    have hb : i.1 + 1 - j.1 + (j.1 - (i.1 + 1)) = i.1 - j.1 + 1 := by omega
    rw [ha, hb]; push_cast; ring
  · by_cases h2 : i.1 + 1 < j.1
    · have hne1 : i ≠ j := fun h => by subst h; omega
      have hne2 : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [if_neg hne1, if_neg hne2, if_neg h1, if_pos h2]
      simp only [natDist]
      have ha : i.1 - j.1 + (j.1 - i.1) = j.1 - i.1 := by omega
      have hb : i.1 + 1 - j.1 + (j.1 - (i.1 + 1)) = j.1 - i.1 - 1 := by omega
      rw [ha, hb]
      have hle : 1 ≤ j.1 - i.1 := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    · rw [if_neg h1, if_neg h2]
      have hcases : j.1 = i.1 ∨ j.1 = i.1 + 1 := by omega
      rcases hcases with hj | hj
      · have heq : i = j := Fin.ext hj.symm
        have hne : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [if_pos heq, if_neg hne]
        have hd : natDist (i.1 + 1) j.1 = 1 := by rw [natDist]; omega
        rw [hd]; norm_num
      · have hne : i ≠ j := fun h => by subst h; omega
        have heq : (⟨i.1 + 1, hi⟩ : Fin (m + 1)) = j := Fin.ext hj.symm
        rw [if_neg hne, if_pos heq]
        have hd : natDist i.1 j.1 = 1 := by rw [natDist]; omega
        rw [hd]; norm_num

/-- Lemma 2.2(i) (Strict Unimodality of `d₀`):
If `d₀` is a symmetric Sinkhorn scaling of `T₀`, then `d₀ i < d₀ (i + 1)` whenever `2 * i + 1 < m`. -/
theorem d0_strict_unimodal {m : ℕ} {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) (hsym : ∀ j : Fin (m + 1), d0 j = d0 (Fin.rev j))
    (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) (hmid : 2 * i.1 + 1 < m) :
    d0 i < d0 ⟨i.1 + 1, hi⟩ := by
  have hinv : ∀ x : Fin (m + 1), (d0 x)⁻¹ = ∑ j : Fin (m + 1), T0 m x j * d0 j := by
    intro x
    have := hd0.2 x
    field_simp [ne_of_gt (hd0.1 x)] at this ⊢
    linarith
  have hdiff : (d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹ =
      (∑ j : Fin (m + 1), if i.1 + 1 < j.1 then d0 j else 0) -
      (∑ j : Fin (m + 1), if j.1 < i.1 then d0 j else 0) := by
    rw [hinv i, hinv ⟨i.1 + 1, hi⟩, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← sub_mul, T0_row_diff i hi j]
    by_cases h1 : j.1 < i.1
    · have h2 : ¬ (i.1 + 1 < j.1) := by omega
      simp [h1, h2]
    · by_cases h2 : i.1 + 1 < j.1
      · simp [h1, h2]
      · simp [h1, h2]
  -- Cancel j < i against m - j > m - i using symmetry d0 j = d0 (rev j)
  have hrev : (∑ j : Fin (m + 1), if j.1 < i.1 then d0 j else 0) =
      ∑ j : Fin (m + 1), if m - i.1 < j.1 then d0 j else 0 := by
    refine (Equiv.sum_comp (revEquiv (m + 1))
      (fun j : Fin (m + 1) => if j.1 < i.1 then d0 j else 0)).symm.trans ?_
    apply Finset.sum_congr rfl; intro j _
    change (if (Fin.rev j).1 < i.1 then d0 (Fin.rev j) else 0) =
      if m - i.1 < j.1 then d0 j else 0
    have hval : (Fin.rev j).1 = m - j.1 := by rw [Fin.val_rev]; omega
    have hiff : (Fin.rev j).1 < i.1 ↔ m - i.1 < j.1 := by rw [hval]; omega
    simp only [hiff, ← hsym j]
  rw [hrev, ← Finset.sum_sub_distrib] at hdiff
  have hpos_diff : 0 < (d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹ := by
    rw [hdiff]
    have hterm_nn : ∀ j : Fin (m + 1),
        0 ≤ (if i.1 + 1 < j.1 then d0 j else 0) - (if m - i.1 < j.1 then d0 j else 0) := by
      intro j
      by_cases h1 : m - i.1 < j.1
      · have h2 : i.1 + 1 < j.1 := by omega
        simp [h1, h2]
      · by_cases h2 : i.1 + 1 < j.1
        · simp [h1, h2, le_of_lt (hd0.1 j)]
        · simp [h1, h2]
    -- Witness index j* = i + 2 satisfies i + 1 < j* ≤ m - i
    set jstar : Fin (m + 1) := ⟨i.1 + 2, by omega⟩
    have hjstar_pos : 0 < (if i.1 + 1 < jstar.1 then d0 jstar else 0) -
        (if m - i.1 < jstar.1 then d0 jstar else 0) := by
      have h1 : i.1 + 1 < jstar.1 := by dsimp [jstar]; omega
      have h2 : ¬ (m - i.1 < jstar.1) := by dsimp [jstar]; omega
      simp [h1, h2, hd0.1 jstar]
    exact Finset.sum_pos' (fun j _ => hterm_nn j) ⟨jstar, Finset.mem_univ jstar, hjstar_pos⟩
  have hlt_inv : (d0 ⟨i.1 + 1, hi⟩)⁻¹ < (d0 i)⁻¹ := by linarith
  exact (inv_lt_inv₀ (hd0.1 ⟨i.1 + 1, hi⟩) (hd0.1 i)).mp hlt_inv

/-- Lemma 2.2(ii) (Smoothness of `d₀`): `|d₀ (i + 1) - d₀ i| < 128 / (m + 1)^2` for `m ≥ 1`. -/
theorem d0_lipschitz {m : ℕ} (hm : 1 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) :
    |d0 ⟨i.1 + 1, hi⟩ - d0 i| < 128 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  have hinv : ∀ x : Fin (m + 1), (d0 x)⁻¹ = ∑ j : Fin (m + 1), T0 m x j * d0 j := by
    intro x
    have := hd0.2 x
    field_simp [ne_of_gt (hd0.1 x)] at this ⊢
    linarith
  have hdiff_abs : |(d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹| ≤ 2 := by
    rw [hinv i, hinv ⟨i.1 + 1, hi⟩, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (m + 1), (T0 m i j * d0 j - T0 m ⟨i.1 + 1, hi⟩ j * d0 j)|
        ≤ ∑ j : Fin (m + 1), |T0 m i j * d0 j - T0 m ⟨i.1 + 1, hi⟩ j * d0 j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m + 1), d0 j := by
          apply Finset.sum_le_sum; intro j _
          rw [← sub_mul, T0_row_diff i hi j, abs_mul, abs_of_pos (hd0.1 j)]
          split_ifs <;> simp [le_of_lt (hd0.1 j)]
      _ ≤ 2 := sum_d_le_two (1 : Equiv.Perm (Fin m)) hd0
  have heq : |d0 ⟨i.1 + 1, hi⟩ - d0 i| =
      d0 i * d0 ⟨i.1 + 1, hi⟩ * |(d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹| := by
    have h1 : d0 ⟨i.1 + 1, hi⟩ - d0 i =
        d0 i * d0 ⟨i.1 + 1, hi⟩ * ((d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹) := by
      field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 ⟨i.1 + 1, hi⟩)]
    rw [h1, abs_mul, abs_of_pos (mul_pos (hd0.1 i) (hd0.1 ⟨i.1 + 1, hi⟩))]
  rw [heq]
  have hdi := d_lt_eight_div_n hm 1 hd0 i
  have hdi1 := d_lt_eight_div_n hm 1 hd0 ⟨i.1 + 1, hi⟩
  have hprod : d0 i * d0 ⟨i.1 + 1, hi⟩ < (8 / ((m + 1 : ℕ) : ℝ)) * (8 / ((m + 1 : ℕ) : ℝ)) :=
    mul_lt_mul'' hdi hdi1 (le_of_lt (hd0.1 i)) (le_of_lt (hd0.1 ⟨i.1 + 1, hi⟩))
  have hprod_pos : 0 < d0 i * d0 ⟨i.1 + 1, hi⟩ := mul_pos (hd0.1 i) (hd0.1 ⟨i.1 + 1, hi⟩)
  calc d0 i * d0 ⟨i.1 + 1, hi⟩ * |(d0 i)⁻¹ - (d0 ⟨i.1 + 1, hi⟩)⁻¹|
      ≤ d0 i * d0 ⟨i.1 + 1, hi⟩ * 2 := mul_le_mul_of_nonneg_left hdiff_abs (le_of_lt hprod_pos)
    _ < ((8 / ((m + 1 : ℕ) : ℝ)) * (8 / ((m + 1 : ℕ) : ℝ))) * 2 := by linarith
    _ = 128 / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring

/-- Total variation distance between two columns of `P`: `d_TV(P_{·, j}, P_{·, k})`. -/
noncomputable def colTV {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) : ℝ :=
  (1 / 2) * ∑ r : Fin n, |P r j - P r k|

/-- Elementary identity: for any two distributions `p, q` summing to `1`,
`(1/2) * ∑ |p r - q r| = 1 - ∑ min(p r, q r)`. -/
lemma half_sum_abs_sub_eq_one_sub_sum_min {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∑ r, p r = 1) (hq : ∑ r, q r = 1) :
    (1 / 2) * ∑ r : Fin n, |p r - q r| = 1 - ∑ r : Fin n, min (p r) (q r) := by
  have hpt : ∀ r : Fin n, |p r - q r| = p r + q r - 2 * min (p r) (q r) := by
    intro r
    rcases le_total (p r) (q r) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
  ring

/-- Strong induction version of `4 * ∑_{r < L} |r - x| ≥ L^2 - 1`. -/
lemma four_mul_sum_abs_sub_ge' : ∀ (L : ℕ) (x : ℤ),
    (L : ℤ) ^ 2 - 1 ≤ 4 * ∑ r ∈ Finset.range L, |(r : ℤ) - x| := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x
    match L with
    | 0 => simp
    | 1 => simp
    | L' + 2 =>
      have hsplit : ∑ r ∈ Finset.range (L' + 2), |(r : ℤ) - x| =
          |(0 : ℤ) - x| + |((L' + 1 : ℕ) : ℤ) - x| +
            ∑ r ∈ Finset.range L', |(r : ℤ) - (x - 1)| := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∑ r ∈ Finset.range L', |((r + 1 : ℕ) : ℤ) - x| =
            ∑ r ∈ Finset.range L', |(r : ℤ) - (x - 1)| := by
          apply Finset.sum_congr rfl; intro r _; congr 1; push_cast; ring
        rw [hmid]; simp only [Nat.cast_zero]; ring
      rw [hsplit]
      have hend : (L' : ℤ) + 1 ≤ |(0 : ℤ) - x| + |((L' + 1 : ℕ) : ℤ) - x| := by
        have htri := abs_add_le ((L' + 1 : ℕ) - x : ℤ) (x - 0)
        have h1 : ((L' + 1 : ℕ) : ℤ) - x + (x - 0) = (L' : ℤ) + 1 := by push_cast; ring
        have h2 : |x - 0| = |(0 : ℤ) - x| := by rw [← abs_neg]; ring_nf
        rw [h1, abs_of_nonneg (by positivity), h2] at htri
        linarith
      have hih := ih L' (by omega) (x - 1)
      push_cast at hend ⊢
      nlinarith

/-- Lemma 2.2(iii) (Dobrushin Contraction of `P₀`):
For every `m ≥ 3` (i.e. `n = m + 1 ≥ 4`) and every pair of columns `j, k`,
`colTV P₀ j k ≤ 125 / 128`. -/
theorem dobrushin_P0_le {m : ℕ} (hm : 3 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) (j k : Fin (m + 1)) :
    colTV (scaledMatrix (T0 m) d0) j k ≤ 125 / 128 := by
  set P0 := scaledMatrix (T0 m) d0
  have hP0_ds : IsDoublyStochastic P0 :=
    isDoublyStochastic_scaledMatrix (toeplitzMatrix_symm 1)
      (fun a b => le_of_lt (toeplitzMatrix_pos 1 a b)) hd0
  unfold colTV
  rw [half_sum_abs_sub_eq_one_sub_sum_min (fun r => P0 r j) (fun r => P0 r k)
    (hP0_ds.2.2 j) (hP0_ds.2.2 k)]
  suffices hmin : (3 : ℝ) / 128 ≤ ∑ r : Fin (m + 1), min (P0 r j) (P0 r k) by linarith
  have hm1 : 1 ≤ m := by omega
  have hpt : ∀ r : Fin (m + 1),
      ((2 * (m : ℝ))⁻¹) ^ 2 * ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ) ≤
        min (P0 r j) (P0 r k) := by
    intro r
    have hdr := d_ge_inv_two_m hm1 1 hd0 r
    have hdj := d_ge_inv_two_m hm1 1 hd0 j
    have hdk := d_ge_inv_two_m hm1 1 hd0 k
    have hinv_nn : (0 : ℝ) ≤ (2 * (m : ℝ))⁻¹ := by positivity
    apply le_min
    · calc ((2 * (m : ℝ))⁻¹) ^ 2 * ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ)
          ≤ ((2 * (m : ℝ))⁻¹ * (2 * (m : ℝ))⁻¹) * (natDist r.1 j.1 : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left _ _) (by positivity)
        _ ≤ (d0 r * d0 j) * T0 m r j := by
            apply mul_le_mul (mul_le_mul hdr hdj hinv_nn (le_of_lt (hd0.1 r)))
              (T0_ge_dist r j) (Nat.cast_nonneg _) (le_of_lt (mul_pos (hd0.1 r) (hd0.1 j)))
        _ = P0 r j := by unfold P0 scaledMatrix; ring
    · calc ((2 * (m : ℝ))⁻¹) ^ 2 * ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ)
          ≤ ((2 * (m : ℝ))⁻¹ * (2 * (m : ℝ))⁻¹) * (natDist r.1 k.1 : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_right _ _) (by positivity)
        _ ≤ (d0 r * d0 k) * T0 m r k := by
            apply mul_le_mul (mul_le_mul hdr hdk hinv_nn (le_of_lt (hd0.1 r)))
              (T0_ge_dist r k) (Nat.cast_nonneg _) (le_of_lt (mul_pos (hd0.1 r) (hd0.1 k)))
        _ = P0 r k := by unfold P0 scaledMatrix; ring
  have hsum_dist : (((m + 1 : ℕ) : ℝ) ^ 2 - 4) / 8 ≤
      ∑ r : Fin (m + 1), ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ) := by
    set a := min j.1 k.1
    set b := max j.1 k.1
    have hab : a ≤ b := min_le_max
    have hb_le : b ≤ m := by
      have : j.1 ≤ m := Nat.le_of_lt_succ j.2
      have : k.1 ≤ m := Nat.le_of_lt_succ k.2
      omega
    set cut := (a + b) / 2 + 1
    have hcut_le : cut ≤ m + 1 := by omega
    have hint : (((m + 1 : ℕ) : ℤ) ^ 2 - 4) ≤
        8 * ∑ r ∈ Finset.range (m + 1),
          ((min (natDist r j.1) (natDist r k.1) : ℕ) : ℤ) := by
      have heq_ab : ∀ r : ℕ, min (natDist r j.1) (natDist r k.1) =
          min (natDist r a) (natDist r b) := by
        intro r
        rcases le_total j.1 k.1 with h | h
        · simp [a, b, min_eq_left h, max_eq_right h]
        · simp [a, b, min_eq_right h, max_eq_left h, min_comm]
      simp_rw [heq_ab]
      have hsplit_range : ∑ r ∈ Finset.range (m + 1), ((min (natDist r a) (natDist r b) : ℕ) : ℤ) =
          (∑ r ∈ Finset.range cut, ((min (natDist r a) (natDist r b) : ℕ) : ℤ)) +
          (∑ r ∈ Finset.range (m + 1 - cut),
            ((min (natDist (cut + r) a) (natDist (cut + r) b) : ℕ) : ℤ)) := by
        have := Finset.sum_range_add (fun r => ((min (natDist r a) (natDist r b) : ℕ) : ℤ))
          cut (m + 1 - cut)
        rw [Nat.add_sub_of_le hcut_le] at this
        exact this
      rw [hsplit_range]
      have hnatDist_int : ∀ u v : ℕ, (natDist u v : ℤ) = |(u : ℤ) - (v : ℤ)| := by
        intro u v
        unfold natDist
        rcases le_total u v with h | h
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hleft : ∑ r ∈ Finset.range cut, |(r : ℤ) - (a : ℤ)| ≤
          ∑ r ∈ Finset.range cut, ((min (natDist r a) (natDist r b) : ℕ) : ℤ) := by
        apply Finset.sum_le_sum; intro r hr
        have hrcut : r < cut := Finset.mem_range.mp hr
        have hle : natDist r a ≤ natDist r b := by rw [natDist, natDist]; omega
        rw [min_eq_left hle, hnatDist_int]
      have hright : ∑ r ∈ Finset.range (m + 1 - cut), |(r : ℤ) - ((b : ℤ) - (cut : ℤ))| ≤
          ∑ r ∈ Finset.range (m + 1 - cut),
            ((min (natDist (cut + r) a) (natDist (cut + r) b) : ℕ) : ℤ) := by
        apply Finset.sum_le_sum; intro r _
        have hle : natDist (cut + r) b ≤ natDist (cut + r) a := by
          rw [natDist, natDist]; omega
        rw [min_eq_right hle, hnatDist_int]
        have heq : ((cut + r : ℕ) : ℤ) - (b : ℤ) = (r : ℤ) - ((b : ℤ) - (cut : ℤ)) := by
          push_cast; ring
        rw [heq]
      have hL1 := four_mul_sum_abs_sub_ge' cut (a : ℤ)
      have hL2 := four_mul_sum_abs_sub_ge' (m + 1 - cut) ((b : ℤ) - (cut : ℤ))
      have hsub : ((m + 1 - cut : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - (cut : ℤ) :=
        Nat.cast_sub hcut_le
      rw [hsub] at hL2
      have hcs : ((m + 1 : ℕ) : ℤ) ^ 2 ≤
          2 * ((cut : ℤ) ^ 2 + (((m + 1 : ℕ) : ℤ) - (cut : ℤ)) ^ 2) := by
        nlinarith [sq_nonneg (2 * (cut : ℤ) - ((m + 1 : ℕ) : ℤ))]
      linarith
    have hcast_sum : (∑ r : Fin (m + 1), ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ)) =
        ((∑ r ∈ Finset.range (m + 1), ((min (natDist r j.1) (natDist r k.1) : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => ((min (natDist r j.1) (natDist r k.1) : ℕ) : ℝ))]
      push_cast; rfl
    rw [hcast_sum]
    have hint_real : (((m + 1 : ℕ) : ℝ) ^ 2 - 4) ≤
        8 * ((∑ r ∈ Finset.range (m + 1), ((min (natDist r j.1) (natDist r k.1) : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hint
    linarith
  have htot : ((2 * (m : ℝ))⁻¹) ^ 2 * ((((m + 1 : ℕ) : ℝ) ^ 2 - 4) / 8) ≤
      ∑ r : Fin (m + 1), min (P0 r j) (P0 r k) := by
    calc ((2 * (m : ℝ))⁻¹) ^ 2 * ((((m + 1 : ℕ) : ℝ) ^ 2 - 4) / 8)
        ≤ ((2 * (m : ℝ))⁻¹) ^ 2 *
            ∑ r : Fin (m + 1), ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_dist (by positivity)
      _ = ∑ r : Fin (m + 1), ((2 * (m : ℝ))⁻¹) ^ 2 *
            ((min (natDist r.1 j.1) (natDist r.1 k.1) : ℕ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ r : Fin (m + 1), min (P0 r j) (P0 r k) :=
          Finset.sum_le_sum (fun r _ => hpt r)
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfinal : (3 : ℝ) / 128 ≤ ((2 * (m : ℝ))⁻¹) ^ 2 * ((((m + 1 : ℕ) : ℝ) ^ 2 - 4) / 8) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    rw [inv_pow]
    field_simp
    push_cast
    nlinarith
  exact le_trans hfinal htot

end ToeplitzPerm
