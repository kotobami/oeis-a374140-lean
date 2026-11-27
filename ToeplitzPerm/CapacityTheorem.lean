import ToeplitzPerm.SinkhornBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement

/-!
# Quantitative Capacity Minimization (Theorem A)

We formalize Section 3 of the paper with zero `sorry` and zero custom `axiom` declarations
(Hardy–Littlewood–Pólya Theorem 371 is passed explicitly as a `Prop` hypothesis `HLP371`):
* `karamata_log_quantitative`: elementary Abel-summation proof of
  `(∑ (b - a)) / M ≤ ∑ (log b - log a)` under weak supermajorization (`0` external hypotheses).
* `spiralPerm`, `spiralRearr`: explicit center-outward spiral bijection on `Fin (m + 1)` and
  symmetric-decreasing rearrangement.
* `genToeplitz_mul_spiralDec_mono`: exact reflection-pairing proof that `T_a(id) v^*` is
  monotone in spiral order for every spiral-decreasing `v^* ≥ 0` and every `0 ≤ x₀ ≤ a₁ ≤ ⋯ ≤ aₘ`.
* `cap_min_general` (Theorem A(1)): `cap (T_a(id)) ≤ cap (T_a(π))` for all `0 ≤ x₀ ≤ a₁ ≤ ⋯ ≤ aₘ`.
* `log_cap_ratio_ge` (Theorem A(2)): for OEIS A374140 (`m ≥ 1`),
  `(quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤ Real.log (cap (toeplitzMatrix π) / cap (T0 m))`.
-/

open Finset BigOperators Matrix Equiv

namespace ToeplitzPerm

/-! ### 1. Quantitative Karamata Inequality for `log` -/

/-- Exact finite Abel summation identity on `Finset.range (r + 1)`. -/
lemma sum_range_abel (f S : ℕ → ℝ) (hS0 : S 0 = 0) :
    ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), f k * (S (k + 1) - S k) =
      f r * S (r + 1) + ∑ k ∈ Finset.range r, (f k - f (k + 1)) * S (k + 1) := by
  intro r
  induction r with
  | zero => simp [hS0]
  | succ t iht =>
    rw [Finset.sum_range_succ, iht, Finset.sum_range_succ]
    ring

/-- Abel summation lower bound for antitone weights and nonnegative prefix sums. -/
lemma abel_sum_antitone_ge {n : ℕ} {c x : Fin n → ℝ} {c0 : ℝ}
    (hc_anti : Antitone c) (hc_ge : ∀ i, c0 ≤ c i)
    (hx_pref : ∀ k : ℕ, k ≤ n → 0 ≤ ∑ i : Fin n, if i.1 < k then x i else 0) :
    c0 * (∑ i : Fin n, x i) ≤ ∑ i : Fin n, c i * x i := by
  cases n with
  | zero => simp
  | succ m =>
    let S : ℕ → ℝ := fun k => ∑ i : Fin (m + 1), if i.1 < k then x i else 0
    have hS0 : S 0 = 0 := by simp [S]
    have hSn : S (m + 1) = ∑ i : Fin (m + 1), x i := by
      unfold S
      apply Finset.sum_congr rfl; intro i _
      simp [i.2]
    have hS_diff : ∀ k : ℕ, (hk : k < m + 1) → S (k + 1) - S k = x ⟨k, hk⟩ := by
      intro k hk
      unfold S
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (m + 1),
          (if i.1 < k + 1 then x i else 0) - (if i.1 < k then x i else 0) =
            if i = ⟨k, hk⟩ then x i else 0 := by
        intro i
        by_cases heq : i = ⟨k, hk⟩
        · subst heq; simp
        · have hv : i.1 ≠ k := fun h => heq (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [heq, hiff]
      simp_rw [hterm]
      simp
    let f : ℕ → ℝ := fun k => if hk : k < m + 1 then c ⟨k, hk⟩ else c0
    have hlhs : ∑ i : Fin (m + 1), c i * x i =
        ∑ k ∈ Finset.range (m + 1), f k * (S (k + 1) - S k) := by
      let g : ℕ → ℝ := fun k => if hk : k < m + 1 then c ⟨k, hk⟩ * x ⟨k, hk⟩ else 0
      have h1 : ∑ i : Fin (m + 1), c i * x i = ∑ i : Fin (m + 1), g i.1 :=
        Finset.sum_congr rfl (fun i _ => by simp only [g, i.2, ↓reduceDIte])
      rw [h1, Fin.sum_univ_eq_sum_range g (m + 1)]
      apply Finset.sum_congr rfl; intro k hk
      have hlt : k < m + 1 := Finset.mem_range.mp hk
      simp only [g, f, hlt, ↓reduceDIte, hS_diff k hlt]
    rw [hlhs, sum_range_abel f S hS0 m]
    have hrem_nn : 0 ≤ ∑ k ∈ Finset.range m, (f k - f (k + 1)) * S (k + 1) := by
      apply Finset.sum_nonneg; intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have h1 : k < m + 1 := by omega
      have h2 : k + 1 < m + 1 := by omega
      have hdiff_nn : 0 ≤ f k - f (k + 1) := by
        simp only [f, h1, h2, ↓reduceDIte]
        have hle : (⟨k, h1⟩ : Fin (m + 1)) ≤ ⟨k + 1, h2⟩ := by
          show k ≤ k + 1; omega
        exact sub_nonneg.mpr (hc_anti hle)
      exact mul_nonneg hdiff_nn (hx_pref (k + 1) (by omega))
    have hfm : c0 ≤ f m := by
      simp only [f, Nat.lt_succ_self, ↓reduceDIte]
      exact hc_ge ⟨m, Nat.lt_succ_self m⟩
    have hSn_nn : 0 ≤ S (m + 1) := hx_pref (m + 1) le_rfl
    have hhead : c0 * S (m + 1) ≤ f m * S (m + 1) :=
      mul_le_mul_of_nonneg_right hfm hSn_nn
    rw [← hSn]
    linarith

/-- Quantitative Karamata inequality for `Real.log` under weak supermajorization:
if `a, b > 0`, `b` is monotone with `b i ≤ M`, and `∑_{i < k} a i ≤ ∑_{i < k} b i` for all `k`,
then `(∑ (b - a)) / M ≤ ∑ (log b - log a)`. -/
theorem karamata_log_quantitative {n : ℕ} {a b : Fin n → ℝ} {M : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hM : 0 < M)
    (hb_mono : Monotone b) (hb_le : ∀ i, b i ≤ M)
    (hsup : ∀ k : ℕ, k ≤ n →
      (∑ i : Fin n, if i.1 < k then a i else 0) ≤
      (∑ i : Fin n, if i.1 < k then b i else 0)) :
    (∑ i : Fin n, (b i - a i)) / M ≤ ∑ i : Fin n, (Real.log (b i) - Real.log (a i)) := by
  have hlog : ∀ i : Fin n, (b i)⁻¹ * (b i - a i) ≤ Real.log (b i) - Real.log (a i) := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos (div_pos (ha i) (hb i))
    rw [Real.log_div (ne_of_gt (ha i)) (ne_of_gt (hb i))] at h1
    have h2 : (b i)⁻¹ * (b i - a i) = 1 - a i / b i := by
      field_simp [ne_of_gt (hb i)]
    linarith
  have hc_anti : Antitone (fun i : Fin n => (b i)⁻¹) := fun i j hij =>
    (inv_le_inv₀ (hb j) (hb i)).mpr (hb_mono hij)
  have hc_ge : ∀ i : Fin n, M⁻¹ ≤ (b i)⁻¹ := fun i =>
    (inv_le_inv₀ hM (hb i)).mpr (hb_le i)
  have hx_pref : ∀ k : ℕ, k ≤ n →
      0 ≤ ∑ i : Fin n, if i.1 < k then (b i - a i) else 0 := by
    intro k hk
    have hsub : ∑ i : Fin n, (if i.1 < k then (b i - a i) else 0) =
        (∑ i : Fin n, if i.1 < k then b i else 0) -
        (∑ i : Fin n, if i.1 < k then a i else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    rw [hsub]
    exact sub_nonneg.mpr (hsup k hk)
  have habel := abel_sum_antitone_ge hc_anti hc_ge hx_pref
  have hsum_log : ∑ i : Fin n, (b i)⁻¹ * (b i - a i) ≤
      ∑ i : Fin n, (Real.log (b i) - Real.log (a i)) :=
    Finset.sum_le_sum (fun i _ => hlog i)
  rw [div_eq_mul_inv, mul_comm]
  exact le_trans habel hsum_log

/-! ### 2. General Symmetric Toeplitz Matrices and Spiral Rearrangement -/

/-- General `(m + 1) × (m + 1)` symmetric Toeplitz matrix with diagonal `x0` and off-diagonal
weights `a ∘ π`. -/
def genToeplitz {m : ℕ} (x0 : ℝ) (a : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if h : i = j then x0 else a (π (distIdx h))

lemma genToeplitz_symm {m : ℕ} (x0 : ℝ) (a : Fin m → ℝ) (π : Equiv.Perm (Fin m))
    (i j : Fin (m + 1)) : genToeplitz x0 a π i j = genToeplitz x0 a π j i := by
  unfold genToeplitz
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceDIte, distIdx_symm h]

lemma toeplitzMatrix_eq_genToeplitz {m : ℕ} (π : Equiv.Perm (Fin m)) :
    toeplitzMatrix π = genToeplitz 1 (fun d : Fin m => (d.1 + 1 : ℝ)) π := by
  ext i j
  unfold toeplitzMatrix genToeplitz
  rfl

/-- Weight at distance `d` for the sorted general Toeplitz matrix `genToeplitz x0 a 1`. -/
def genWeight {m : ℕ} (x0 : ℝ) (a : Fin m → ℝ) (d : ℕ) : ℝ :=
  if h0 : d = 0 then x0 else if hd : d - 1 < m then a ⟨d - 1, hd⟩ else 0

lemma genToeplitz_one_apply {m : ℕ} (x0 : ℝ) (a : Fin m → ℝ) (i j : Fin (m + 1)) :
    genToeplitz x0 a 1 i j = genWeight x0 a (natDist i.1 j.1) := by
  unfold genToeplitz genWeight
  by_cases h : i = j
  · subst h; simp [natDist_self]
  · have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne (Fin.val_ne_of_ne h)
    have hne0 : natDist i.1 j.1 ≠ 0 := Nat.ne_of_gt hpos
    have hlt : natDist i.1 j.1 - 1 < m := by
      have : natDist i.1 j.1 ≤ m := by unfold natDist; omega
      omega
    simp only [h, hne0, hlt, ↓reduceDIte, Equiv.Perm.one_apply, distIdx]

lemma genWeight_mono {m : ℕ} {x0 : ℝ} {a : Fin m → ℝ}
    (ha0 : ∀ d, x0 ≤ a d) (ha_mono : Monotone a) {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (hd2 : d₂ ≤ m) :
    genWeight x0 a d₁ ≤ genWeight x0 a d₂ := by
  unfold genWeight
  by_cases h1 : d₁ = 0
  · subst h1
    by_cases h2 : d₂ = 0
    · subst h2; simp
    · have h2lt : d₂ - 1 < m := by omega
      simp only [↓reduceDIte, h2, h2lt]
      exact ha0 _
  · have h2 : d₂ ≠ 0 := by omega
    have h1lt : d₁ - 1 < m := by omega
    have h2lt : d₂ - 1 < m := by omega
    simp only [h1, h2, h1lt, h2lt, ↓reduceDIte]
    exact ha_mono (show (⟨d₁ - 1, h1lt⟩ : Fin m) ≤ ⟨d₂ - 1, h2lt⟩ by show d₁ - 1 ≤ d₂ - 1; omega)

/-- Center-outward spiral bijection on `Fin (m + 1)`:
`0 ↦ m/2, 1 ↦ m/2 + 1, 2 ↦ m/2 - 1, 3 ↦ m/2 + 2, 4 ↦ m/2 - 2, ...` -/
def spiralPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun t :=
    ⟨if t.1 % 2 = 0 then m / 2 - t.1 / 2 else m / 2 + t.1 / 2 + 1, by
      split_ifs <;> omega⟩
  invFun x :=
    ⟨if x.1 ≤ m / 2 then 2 * (m / 2 - x.1) else 2 * (x.1 - m / 2) - 1, by
      split_ifs <;> omega⟩
  left_inv t := by
    ext; dsimp
    split_ifs <;> omega
  right_inv x := by
    ext; dsimp
    split_ifs <;> omega

/-- Symmetric-decreasing (spiral) rearrangement of `v : Fin (m + 1) → ℝ`:
places the largest value at `spiralPerm m 0`, the second largest at `spiralPerm m 1`, etc. -/
noncomputable def spiralRearr {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun i => v (Tuple.sortDesc v ((spiralPerm m).symm i))

/-- Permutation realizing `spiralRearr v = v ∘ spiralRearrPerm v`. -/
noncomputable def spiralRearrPerm {m : ℕ} (v : Fin (m + 1) → ℝ) : Equiv.Perm (Fin (m + 1)) :=
  (spiralPerm m).symm.trans (Tuple.sortDesc v)

lemma spiralRearr_eq_comp {m : ℕ} (v : Fin (m + 1) → ℝ) :
    spiralRearr v = v ∘ spiralRearrPerm v := rfl

lemma spiralRearr_comp_spiralPerm_antitone {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Antitone (spiralRearr v ∘ spiralPerm m) := by
  have h : spiralRearr v ∘ spiralPerm m = v ∘ Tuple.sortDesc v := by
    ext t; simp [spiralRearr]
  rw [h]
  exact Tuple.antitone_sortDesc v

lemma spiralRearr_nonneg {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin (m + 1)) :
    0 ≤ spiralRearr v i :=
  hv _

lemma spiralRearr_pos {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 < v i) (i : Fin (m + 1)) :
    0 < spiralRearr v i :=
  hv _

lemma prod_spiralRearr {m : ℕ} (v : Fin (m + 1) → ℝ) :
    ∏ i : Fin (m + 1), spiralRearr v i = ∏ i : Fin (m + 1), v i :=
  Equiv.prod_comp (spiralRearrPerm v) v

/-- Indicator of a subset `I : Finset (Fin (m + 1))` as a `0/1` vector. -/
def indVec {m : ℕ} (I : Finset (Fin (m + 1))) : Fin (m + 1) → ℝ :=
  fun i => if i ∈ I then 1 else 0

/-- The symmetric-decreasing rearrangement of `indVec I` is the indicator of the first `I.card`
indices in spiral order! -/
lemma spiralRearr_indVec {m : ℕ} (I : Finset (Fin (m + 1))) (i : Fin (m + 1)) :
    spiralRearr (indVec I) i = if ((spiralPerm m).symm i).1 < I.card then 1 else 0 := by
  set t : Fin (m + 1) := (spiralPerm m).symm i
  set f : Fin (m + 1) → ℝ := indVec I ∘ Tuple.sortDesc (indVec I)
  change f t = if t.1 < I.card then 1 else 0
  have hf_anti : Antitone f := Tuple.antitone_sortDesc (indVec I)
  have hf_val : ∀ s : Fin (m + 1), f s = 0 ∨ f s = 1 := fun s => by
    unfold f indVec; dsimp; split_ifs <;> simp
  have hf_sum : ∑ s : Fin (m + 1), f s = (I.card : ℝ) := by
    have h1 : ∑ s : Fin (m + 1), f s = ∑ j : Fin (m + 1), indVec I j :=
      Equiv.sum_comp (Tuple.sortDesc (indVec I)) (indVec I)
    rw [h1]
    unfold indVec
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : Finset.univ.filter (fun j : Fin (m + 1) => j ∈ I) = I := by
      ext j; simp
    rw [this]
  -- Count how many s have f s = 1; since f is antitone 0/1-valued, f s = 1 iff s.1 < I.card!
  by_cases hlt : t.1 < I.card
  · rw [if_pos hlt]
    by_contra hne
    have hft0 : f t = 0 := (hf_val t).resolve_right hne
    have hzero_ge : ∀ s : Fin (m + 1), t.1 ≤ s.1 → f s = 0 := by
      intro s hs
      have hle : f s ≤ f t := hf_anti hs
      rcases hf_val s with h0 | h1
      · exact h0
      · linarith
    have hsum_le : ∑ s : Fin (m + 1), f s ≤ (t.1 : ℝ) := by
      have hle : ∀ s : Fin (m + 1), f s ≤ if s.1 < t.1 then 1 else 0 := by
        intro s
        by_cases hst : s.1 < t.1
        · rw [if_pos hst]; rcases hf_val s with h0 | h1 <;> linarith
        · rw [if_neg hst, hzero_ge s (by omega)]
      calc ∑ s : Fin (m + 1), f s
          ≤ ∑ s : Fin (m + 1), (if s.1 < t.1 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun s _ => hle s)
        _ = (t.1 : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.filter (fun s : Fin (m + 1) => s.1 < t.1)).card = t.1 := by
              have himg : (Finset.univ.filter (fun s : Fin (m + 1) => s.1 < t.1)).image Fin.val =
                  Finset.range t.1 := by
                ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨s, hs, rfl⟩; exact hs
                · intro hx; exact ⟨⟨x, lt_trans hx t.2⟩, hx, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
            rw [hcard]
    have : (I.card : ℝ) ≤ (t.1 : ℝ) := by linarith
    have : I.card ≤ t.1 := by exact_mod_cast this
    omega
  · rw [if_neg hlt]
    by_contra hne
    have hft1 : f t = 1 := (hf_val t).resolve_left hne
    have hone_le : ∀ s : Fin (m + 1), s.1 ≤ t.1 → f s = 1 := by
      intro s hs
      have hge : f t ≤ f s := hf_anti hs
      rcases hf_val s with h0 | h1
      · linarith
      · exact h1
    have hsum_ge : ((t.1 + 1 : ℕ) : ℝ) ≤ ∑ s : Fin (m + 1), f s := by
      have hge : ∀ s : Fin (m + 1), (if s.1 < t.1 + 1 then (1 : ℝ) else 0) ≤ f s := by
        intro s
        by_cases hst : s.1 < t.1 + 1
        · rw [if_pos hst, hone_le s (by omega)]
        · rw [if_neg hst]; rcases hf_val s with h0 | h1 <;> linarith
      calc ((t.1 + 1 : ℕ) : ℝ)
          = ∑ s : Fin (m + 1), (if s.1 < t.1 + 1 then (1 : ℝ) else 0) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.filter (fun s : Fin (m + 1) => s.1 < t.1 + 1)).card =
                t.1 + 1 := by
              have himg : (Finset.univ.filter (fun s : Fin (m + 1) => s.1 < t.1 + 1)).image Fin.val =
                  Finset.range (t.1 + 1) := by
                ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨s, hs, rfl⟩; exact hs
                · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
            rw [hcard]
        _ ≤ ∑ s : Fin (m + 1), f s := Finset.sum_le_sum (fun s _ => hge s)
    have : ((t.1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) := by linarith
    have : t.1 + 1 ≤ I.card := by exact_mod_cast this
    omega

/-! ### 3. Monotonicity of `T_a(id) v^*` in Spiral Order (Reflection-Pairing Lemma) -/

/-- Exact reflection-pairing lemma: for any `0 ≤ x0 ≤ a 0 ≤ ⋯ ≤ a (m - 1)` and any nonnegative
vector `v` that is antitone in `spiralPerm m`, the matrix-vector product `T_a(1) v` is monotone
in `spiralPerm m` (smallest at the center, increasing outward in spiral order). -/
theorem genToeplitz_mul_spiralDec_mono {m : ℕ} {x0 : ℝ} {a : Fin m → ℝ}
    (ha0 : ∀ d, x0 ≤ a d) (ha_mono : Monotone a)
    {v : Fin (m + 1) → ℝ} (hv_nn : ∀ i, 0 ≤ v i)
    (hv_anti : Antitone (v ∘ spiralPerm m)) :
    Monotone (fun t : Fin (m + 1) =>
      ∑ j : Fin (m + 1), genToeplitz x0 a 1 (spiralPerm m t) j * v j) := by
  -- Suffices to check adjacent steps t and t + 1
  have hstep : ∀ t : ℕ, (ht : t + 1 < m + 1) →
      (∑ j : Fin (m + 1), genToeplitz x0 a 1 (spiralPerm m ⟨t, by omega⟩) j * v j) ≤
      (∑ j : Fin (m + 1), genToeplitz x0 a 1 (spiralPerm m ⟨t + 1, ht⟩) j * v j) := by
    intro t ht
    set p := spiralPerm m ⟨t, by omega⟩
    set q := spiralPerm m ⟨t + 1, ht⟩
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin (m + 1),
        genToeplitz x0 a 1 q j * v j - genToeplitz x0 a 1 p j * v j =
          (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j := by
      intro j; rw [genToeplitz_one_apply, genToeplitz_one_apply]; ring
    simp_rw [hrew]
    by_cases hpar : t % 2 = 0
    · -- Even t: p = m/2 - t/2, q = m/2 + t/2 + 1, so p + q = 2*(m/2) + 1 and p < q.
      have hpv : p.1 = m / 2 - t / 2 := by simp [p, spiralPerm, hpar]
      have hqv : q.1 = m / 2 + t / 2 + 1 := by
        have hodd : (t + 1) % 2 ≠ 0 := by omega
        have hdiv : (t + 1) / 2 = t / 2 := by omega
        simp [q, spiralPerm, hodd, hdiv]
      set S : ℕ := 2 * (m / 2) + 1
      set L := Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ m / 2 ∧ S - j.1 ≤ m)
      set R := Finset.univ.filter (fun j : Fin (m + 1) => m / 2 < j.1)
      set U := Finset.univ.filter (fun j : Fin (m + 1) => j.1 ≤ m / 2 ∧ m < S - j.1)
      have hpart : (Finset.univ : Finset (Fin (m + 1))) = L ∪ R ∪ U := by
        ext j; simp only [L, R, U, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]; omega
      have hd1 : Disjoint L R := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint (L ∪ R) U := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [L, R, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1 <;> omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have hLR : 0 ≤ (∑ j ∈ L, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j) +
          (∑ j ∈ R, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j) := by
        let refl : Fin (m + 1) → Fin (m + 1) := fun j =>
          if h : S - j.1 < m + 1 then ⟨S - j.1, h⟩ else j
        have hR_refl : ∑ j ∈ R, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j =
            ∑ j ∈ L, -(genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v (refl j) := by
          refine Finset.sum_bij (fun j _ => refl j) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [R, L, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hlt : S - j.1 < m + 1 := by omega
            simp only [refl, hlt, ↓reduceDIte]; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            have h1 : S - j₁.1 < m + 1 := by omega
            have h2 : S - j₂.1 < m + 1 := by omega
            simp only [refl, h1, h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro j hj
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 : S - j.1 < m + 1 := by omega
            refine ⟨⟨S - j.1, h1⟩, ?_, ?_⟩
            · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · have h2 : S - (S - j.1) < m + 1 := by omega
              simp only [refl, h2, ↓reduceDIte]; ext; dsimp; omega
          · intro j hj
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 : S - j.1 < m + 1 := by omega
            have h2 : S - (S - j.1) < m + 1 := by omega
            have hrr : refl (refl j) = j := by
              simp only [refl, h1, h2, ↓reduceDIte]; ext; dsimp; omega
            rw [hrr]
            have hval : (refl j).1 = S - j.1 := by simp only [refl, h1, ↓reduceDIte]
            have hd1' : natDist q.1 j.1 = natDist p.1 (refl j).1 := by rw [hval]; unfold natDist; omega
            have hd2' : natDist p.1 j.1 = natDist q.1 (refl j).1 := by rw [hval]; unfold natDist; omega
            rw [hd1', hd2']; ring
        rw [hR_refl, ← Finset.sum_add_distrib]
        apply Finset.sum_nonneg; intro j hj
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : S - j.1 < m + 1 := by omega
        have hval : (refl j).1 = S - j.1 := by simp only [refl, hlt, ↓reduceDIte]
        have hdist_le : natDist p.1 j.1 ≤ natDist q.1 j.1 := by unfold natDist; omega
        have hdist_m : natDist q.1 j.1 ≤ m := by unfold natDist; omega
        have hw_ge : 0 ≤ genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1) :=
          sub_nonneg.mpr (genWeight_mono ha0 ha_mono hdist_le hdist_m)
        -- Compare spiral ranks: (spiralPerm m).symm j ≤ (spiralPerm m).symm (refl j)
        have hrank : ((spiralPerm m).symm j).1 ≤ ((spiralPerm m).symm (refl j)).1 := by
          simp only [spiralPerm, Equiv.coe_fn_symm_mk, hval]
          split_ifs <;> omega
        have hv_ge : v (refl j) ≤ v j := by
          have := hv_anti hrank
          simpa [Function.comp_apply] using this
        have hfac : (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j +
            -(genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v (refl j) =
            (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * (v j - v (refl j)) := by ring
        rw [hfac]
        exact mul_nonneg hw_ge (sub_nonneg.mpr hv_ge)
      have hU_nn : 0 ≤ ∑ j ∈ U, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j := by
        apply Finset.sum_nonneg; intro j hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hdist_le : natDist p.1 j.1 ≤ natDist q.1 j.1 := by unfold natDist; omega
        have hdist_m : natDist q.1 j.1 ≤ m := by unfold natDist; omega
        exact mul_nonneg (sub_nonneg.mpr (genWeight_mono ha0 ha_mono hdist_le hdist_m)) (hv_nn j)
      linarith
    · -- Odd t: p = m/2 + t/2 + 1, q = m/2 - t/2 - 1, so p + q = 2*(m/2) and q < p.
      have hpv : p.1 = m / 2 + t / 2 + 1 := by simp [p, spiralPerm, hpar]
      have hqv : q.1 = m / 2 - (t + 1) / 2 := by
        have hev : (t + 1) % 2 = 0 := by omega
        simp [q, spiralPerm, hev]
      have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
      set S : ℕ := 2 * (m / 2)
      set L := Finset.univ.filter (fun j : Fin (m + 1) => j.1 < m / 2)
      set R := Finset.univ.filter (fun j : Fin (m + 1) => m / 2 < j.1 ∧ j.1 ≤ S)
      set U := Finset.univ.filter (fun j : Fin (m + 1) => j.1 = m / 2 ∨ S < j.1)
      have hpart : (Finset.univ : Finset (Fin (m + 1))) = L ∪ R ∪ U := by
        ext j; simp only [L, R, U, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]; omega
      have hd1 : Disjoint L R := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hd2 : Disjoint (L ∪ R) U := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [L, R, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1 <;> omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have hLR : 0 ≤ (∑ j ∈ L, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j) +
          (∑ j ∈ R, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j) := by
        let refl : Fin (m + 1) → Fin (m + 1) := fun j =>
          if h : S - j.1 < m + 1 then ⟨S - j.1, h⟩ else j
        have hL_refl : ∑ j ∈ L, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j =
            ∑ j ∈ R, -(genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v (refl j) := by
          refine Finset.sum_bij (fun j _ => refl j) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hlt : S - j.1 < m + 1 := by omega
            simp only [refl, hlt, ↓reduceDIte]; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            have h1 : S - j₁.1 < m + 1 := by omega
            have h2 : S - j₂.1 < m + 1 := by omega
            simp only [refl, h1, h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro j hj
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 : S - j.1 < m + 1 := by omega
            refine ⟨⟨S - j.1, h1⟩, ?_, ?_⟩
            · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · have h2 : S - (S - j.1) < m + 1 := by omega
              simp only [refl, h2, ↓reduceDIte]; ext; dsimp; omega
          · intro j hj
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 : S - j.1 < m + 1 := by omega
            have h2 : S - (S - j.1) < m + 1 := by omega
            have hrr : refl (refl j) = j := by
              simp only [refl, h1, h2, ↓reduceDIte]; ext; dsimp; omega
            rw [hrr]
            have hval : (refl j).1 = S - j.1 := by simp only [refl, h1, ↓reduceDIte]
            have hd1' : natDist q.1 j.1 = natDist p.1 (refl j).1 := by rw [hval]; unfold natDist; omega
            have hd2' : natDist p.1 j.1 = natDist q.1 (refl j).1 := by rw [hval]; unfold natDist; omega
            rw [hd1', hd2']; ring
        rw [hL_refl, ← Finset.sum_add_distrib]
        apply Finset.sum_nonneg; intro j hj
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : S - j.1 < m + 1 := by omega
        have hval : (refl j).1 = S - j.1 := by simp only [refl, hlt, ↓reduceDIte]
        have hdist_le : natDist p.1 j.1 ≤ natDist q.1 j.1 := by unfold natDist; omega
        have hdist_m : natDist q.1 j.1 ≤ m := by unfold natDist; omega
        have hw_ge : 0 ≤ genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1) :=
          sub_nonneg.mpr (genWeight_mono ha0 ha_mono hdist_le hdist_m)
        have hrank : ((spiralPerm m).symm j).1 ≤ ((spiralPerm m).symm (refl j)).1 := by
          simp only [spiralPerm, Equiv.coe_fn_symm_mk, hval]
          split_ifs <;> omega
        have hv_ge : v (refl j) ≤ v j := by
          have := hv_anti hrank
          simpa [Function.comp_apply] using this
        have hfac : -(genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v (refl j) +
            (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j =
            (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * (v j - v (refl j)) := by ring
        rw [hfac]
        exact mul_nonneg hw_ge (sub_nonneg.mpr hv_ge)
      have hU_nn : 0 ≤ ∑ j ∈ U, (genWeight x0 a (natDist q.1 j.1) - genWeight x0 a (natDist p.1 j.1)) * v j := by
        apply Finset.sum_nonneg; intro j hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hdist_le : natDist p.1 j.1 ≤ natDist q.1 j.1 := by unfold natDist; omega
        have hdist_m : natDist q.1 j.1 ≤ m := by unfold natDist; omega
        exact mul_nonneg (sub_nonneg.mpr (genWeight_mono ha0 ha_mono hdist_le hdist_m)) (hv_nn j)
      linarith
  -- Induct on distance b.1 - a.1 from adjacent steps
  intro s₁ s₂ hle
  have hind : ∀ d : ℕ, ∀ s : Fin (m + 1), (hs : s.1 + d < m + 1) →
      (∑ j : Fin (m + 1), genToeplitz x0 a 1 (spiralPerm m s) j * v j) ≤
      (∑ j : Fin (m + 1), genToeplitz x0 a 1 (spiralPerm m ⟨s.1 + d, hs⟩) j * v j) := by
    intro d
    induction d with
    | zero => intro s _; simp
    | succ r ihr =>
      intro s hs
      have hs1 : s.1 + r < m + 1 := by omega
      exact le_trans (ihr s hs1) (hstep (s.1 + r) hs)
  have heq : s₂ = ⟨s₁.1 + (s₂.1 - s₁.1), by omega⟩ := by ext; dsimp; omega
  rw [heq]
  exact hind (s₂.1 - s₁.1) s₁ (by omega)

/-! ### 4. Hardy–Littlewood–Pólya Theorem 371 Hypothesis & Theorem A -/

/-- Hardy–Littlewood–Pólya Theorem 371 (discrete symmetric rearrangement inequality on `ℤ`, 1934):
for any `0 ≤ x0 ≤ a 0 ≤ ⋯ ≤ a (m - 1)`, any `π : Equiv.Perm (Fin m)`, and any `f, g ≥ 0`,
`⟨f^*, T_a(id) g^*⟩ ≤ ⟨f, T_a(π) g⟩`. -/
def HLP371 (m : ℕ) : Prop :=
  ∀ (x0 : ℝ) (a : Fin m → ℝ), 0 ≤ x0 → (∀ d, x0 ≤ a d) → Monotone a →
    ∀ (π : Equiv.Perm (Fin m)) (f g : Fin (m + 1) → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        spiralRearr f i * genToeplitz x0 a 1 i j * spiralRearr g j ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        f i * genToeplitz x0 a π i j * g j

/-- Core quantitative comparison for ANY positive test vector `v`:
assuming `HLP371 m`, letting `u i := (T_a(π) v)_i` and `w i := (T_a(id) v^*)_i`,
if `u i ≤ M` (`M > 0`), then
`(∑ (u - w)) / M ≤ Real.log (capObj (T_a(π)) v / capObj (T_a(id)) v^*)`. -/
theorem log_capObj_ratio_ge_of_HLP {m : ℕ} (hHLP : HLP371 m)
    {x0 : ℝ} {a : Fin m → ℝ} (hx0 : 0 < x0) (ha0 : ∀ d, x0 ≤ a d) (ha_mono : Monotone a)
    (π : Equiv.Perm (Fin m)) {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 < v i)
    {M : ℝ} (hM : 0 < M) (hM_ge : ∀ i, (∑ j, genToeplitz x0 a π i j * v j) ≤ M) :
    ((∑ i, ∑ j, genToeplitz x0 a π i j * v j) -
      (∑ i, ∑ j, genToeplitz x0 a 1 i j * spiralRearr v j)) / M ≤
      Real.log (capObj (genToeplitz x0 a π) v / capObj (genToeplitz x0 a 1) (spiralRearr v)) := by
  set u : Fin (m + 1) → ℝ := fun i => ∑ j, genToeplitz x0 a π i j * v j
  set w : Fin (m + 1) → ℝ := fun i => ∑ j, genToeplitz x0 a 1 i j * spiralRearr v j
  have hT_pos : ∀ σ : Equiv.Perm (Fin m), ∀ i j, 0 < genToeplitz x0 a σ i j := by
    intro σ i j; unfold genToeplitz; split_ifs
    · exact hx0
    · exact lt_of_lt_of_le hx0 (ha0 _)
  have hu_pos : ∀ i, 0 < u i := fun i =>
    Finset.sum_pos (fun j _ => mul_pos (hT_pos π i j) (hv j)) Finset.univ_nonempty
  have hw_pos : ∀ i, 0 < w i := fun i =>
    Finset.sum_pos (fun j _ => mul_pos (hT_pos 1 i j) (spiralRearr_pos hv j)) Finset.univ_nonempty
  set uS : Fin (m + 1) → ℝ := u ∘ Tuple.sort u
  set wS : Fin (m + 1) → ℝ := w ∘ spiralPerm m
  have huS_mono : Monotone uS := Tuple.monotone_sort u
  have hwS_mono : Monotone wS :=
    genToeplitz_mul_spiralDec_mono ha0 ha_mono (fun i => le_of_lt (spiralRearr_pos hv i))
      (spiralRearr_comp_spiralPerm_antitone v)
  -- Weak supermajorization: for every k ≤ m + 1, ∑_{t < k} wS t ≤ ∑_{t < k} uS t
  have hsup : ∀ k : ℕ, k ≤ m + 1 →
      (∑ t : Fin (m + 1), if t.1 < k then wS t else 0) ≤
      (∑ t : Fin (m + 1), if t.1 < k then uS t else 0) := by
    intro k hk
    set I : Finset (Fin (m + 1)) :=
      (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < k)).image (Tuple.sort u)
    have hI_card : I.card = k := by
      rw [Finset.card_image_of_injective _ (Tuple.sort u).injective]
      have himg : (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < k)).image Fin.val =
          Finset.range k := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hhlp := hHLP x0 a (le_of_lt hx0) ha0 ha_mono π (indVec I) v
      (fun i => by unfold indVec; split_ifs <;> norm_num) (fun i => le_of_lt (hv i))
    have hlhs_eq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        spiralRearr (indVec I) i * genToeplitz x0 a 1 i j * spiralRearr v j =
        ∑ t : Fin (m + 1), if t.1 < k then wS t else 0 := by
      have h1 : ∀ i : Fin (m + 1),
          ∑ j : Fin (m + 1), spiralRearr (indVec I) i * genToeplitz x0 a 1 i j * spiralRearr v j =
            spiralRearr (indVec I) i * w i := by
        intro i; unfold w; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [h1]
      rw [← Equiv.sum_comp (spiralPerm m) (fun i => spiralRearr (indVec I) i * w i)]
      apply Finset.sum_congr rfl; intro t _
      rw [spiralRearr_indVec I (spiralPerm m t), symm_apply_apply, hI_card]
      split_ifs <;> simp [wS]
    have hrhs_eq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        indVec I i * genToeplitz x0 a π i j * v j =
        ∑ t : Fin (m + 1), if t.1 < k then uS t else 0 := by
      have h1 : ∀ i : Fin (m + 1),
          ∑ j : Fin (m + 1), indVec I i * genToeplitz x0 a π i j * v j =
            indVec I i * u i := by
        intro i; unfold u; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [h1]
      rw [← Equiv.sum_comp (Tuple.sort u) (fun i => indVec I i * u i)]
      apply Finset.sum_congr rfl; intro t _
      unfold indVec
      have hmem : Tuple.sort u t ∈ I ↔ t.1 < k := by
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hse⟩
          have : s = t := (Tuple.sort u).injective hse
          subst this; exact hs
        · intro ht; exact ⟨t, ht, rfl⟩
      simp only [hmem, uS, Function.comp_apply]
      split_ifs <;> simp
    rw [← hlhs_eq, ← hrhs_eq]
    exact hhlp
  -- Apply quantitative Karamata to wS and uS
  have hkar := karamata_log_quantitative (fun t => hw_pos _) (fun t => hu_pos _) hM
    huS_mono (fun t => hM_ge _) hsup
  -- Match sums of uS, wS with sums of u, w and rewrite log ratio of capObj
  have hsum_u : ∑ t : Fin (m + 1), u (Tuple.sort u t) = ∑ i : Fin (m + 1), u i :=
    Equiv.sum_comp (Tuple.sort u) u
  have hsum_w : ∑ t : Fin (m + 1), w (spiralPerm m t) = ∑ i : Fin (m + 1), w i :=
    Equiv.sum_comp (spiralPerm m) w
  have hsum_logu : ∑ t : Fin (m + 1), Real.log (u (Tuple.sort u t)) = ∑ i : Fin (m + 1), Real.log (u i) :=
    Equiv.sum_comp (Tuple.sort u) (fun i => Real.log (u i))
  have hsum_logw : ∑ t : Fin (m + 1), Real.log (w (spiralPerm m t)) = ∑ i : Fin (m + 1), Real.log (w i) :=
    Equiv.sum_comp (spiralPerm m) (fun i => Real.log (w i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_u, hsum_w, hsum_logu, hsum_logw] at hkar
  have hlog_cap : Real.log (capObj (genToeplitz x0 a π) v /
        capObj (genToeplitz x0 a 1) (spiralRearr v)) =
      (∑ i : Fin (m + 1), Real.log (u i)) - ∑ i : Fin (m + 1), Real.log (w i) := by
    unfold capObj
    have hpu : 0 < ∏ i : Fin (m + 1), u i := Finset.prod_pos (fun i _ => hu_pos i)
    have hpw : 0 < ∏ i : Fin (m + 1), w i := Finset.prod_pos (fun i _ => hw_pos i)
    have hpv : 0 < ∏ i : Fin (m + 1), v i := Finset.prod_pos (fun i _ => hv i)
    have hratio : (∏ i, u i) / (∏ i, v i) / ((∏ i, w i) / (∏ i, spiralRearr v i)) =
        (∏ i, u i) / (∏ i, w i) := by
      rw [prod_spiralRearr v]
      field_simp [ne_of_gt hpv, ne_of_gt hpw]
    change Real.log ((∏ i, u i) / (∏ i, v i) / ((∏ i, w i) / (∏ i, spiralRearr v i))) = _
    rw [hratio, Real.log_div (ne_of_gt hpu) (ne_of_gt hpw),
      Real.log_prod (fun i _ => ne_of_gt (hu_pos i)),
      Real.log_prod (fun i _ => ne_of_gt (hw_pos i))]
  rw [hlog_cap]
  exact hkar

/-- Elementary lower bound `x0 ^ (m + 1) ≤ capObj (genToeplitz x0 a π) v` for `x0 > 0`, `a ≥ x0`. -/
lemma capObj_ge_diag_pow {m : ℕ} {x0 : ℝ} {a : Fin m → ℝ}
    (hx0 : 0 < x0) (ha0 : ∀ d, x0 ≤ a d) (π : Equiv.Perm (Fin m))
    {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 < v i) :
    x0 ^ (m + 1) ≤ capObj (genToeplitz x0 a π) v := by
  unfold capObj
  have hpv : 0 < ∏ i : Fin (m + 1), v i := Finset.prod_pos (fun i _ => hv i)
  rw [le_div_iff₀ hpv]
  have hrow : ∀ i : Fin (m + 1), x0 * v i ≤ ∑ j : Fin (m + 1), genToeplitz x0 a π i j * v j := by
    intro i
    have hdiag : genToeplitz x0 a π i i * v i = x0 * v i := by simp [genToeplitz]
    rw [← hdiag]
    exact Finset.single_le_sum (fun j _ => by
      have hT : 0 ≤ genToeplitz x0 a π i j := by
        unfold genToeplitz; split_ifs
        · exact le_of_lt hx0
        · exact le_of_lt (lt_of_lt_of_le hx0 (ha0 _))
      exact mul_nonneg hT (le_of_lt (hv j))) (Finset.mem_univ i)
  calc x0 ^ (m + 1) * ∏ i : Fin (m + 1), v i
      = (∏ _i : Fin (m + 1), x0) * ∏ i : Fin (m + 1), v i := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∏ i : Fin (m + 1), (x0 * v i) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ i : Fin (m + 1), ∑ j : Fin (m + 1), genToeplitz x0 a π i j * v j := by
        have hprod_le : ∀ (s : Finset (Fin (m + 1))),
            ∏ i ∈ s, (x0 * v i) ≤
              ∏ i ∈ s, ∑ j : Fin (m + 1), genToeplitz x0 a π i j * v j := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert b s hb ih =>
            rw [Finset.prod_insert hb, Finset.prod_insert hb]
            exact mul_le_mul (hrow b) ih
              (Finset.prod_nonneg (fun i _ => mul_nonneg (le_of_lt hx0) (le_of_lt (hv i))))
              (le_trans (mul_nonneg (le_of_lt hx0) (le_of_lt (hv b))) (hrow b))
        exact hprod_le Finset.univ

/-- Theorem A(1) (All-`n` Capacity Minimization for General Weights):
For every `m : ℕ`, any positive weights `0 < x0 ≤ a 0 ≤ ⋯ ≤ a (m - 1)`, and any permutation `π`,
`cap (T_a(id)) ≤ cap (T_a(π))`. -/
theorem cap_min_general {m : ℕ} (hHLP : HLP371 m)
    {x0 : ℝ} {a : Fin m → ℝ} (hx0 : 0 < x0) (ha0 : ∀ d, x0 ≤ a d) (ha_mono : Monotone a)
    (π : Equiv.Perm (Fin m)) :
    cap (genToeplitz x0 a 1) ≤ cap (genToeplitz x0 a π) := by
  unfold cap
  have hbdd : BddBelow { y : ℝ | ∃ v : Fin (m + 1) → ℝ, (∀ i, 0 < v i) ∧
      y = capObj (genToeplitz x0 a 1) v } :=
    ⟨x0 ^ (m + 1), by rintro y ⟨v, hv, rfl⟩; exact capObj_ge_diag_pow hx0 ha0 1 hv⟩
  apply le_csInf
  · exact ⟨capObj (genToeplitz x0 a π) (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
  · rintro y ⟨v, hv, rfl⟩
    obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ
      (fun i => ∑ j, genToeplitz x0 a π i j * v j) Finset.univ_nonempty
    set M := ∑ j, genToeplitz x0 a π i_max j * v j
    have hM : 0 < M := Finset.sum_pos (fun j _ => by
      have hT : 0 < genToeplitz x0 a π i_max j := by
        unfold genToeplitz; split_ifs
        · exact hx0
        · exact lt_of_lt_of_le hx0 (ha0 _)
      exact mul_pos hT (hv j)) Finset.univ_nonempty
    have hrat := log_capObj_ratio_ge_of_HLP hHLP hx0 ha0 ha_mono π hv hM
      (fun i => hi_max i (Finset.mem_univ i))
    have htot_nn : 0 ≤ (∑ i, ∑ j, genToeplitz x0 a π i j * v j) -
        (∑ i, ∑ j, genToeplitz x0 a 1 i j * spiralRearr v j) := by
      have h1 := hHLP x0 a (le_of_lt hx0) ha0 ha_mono π (fun _ => 1) v
        (fun _ => zero_le_one) (fun i => le_of_lt (hv i))
      have hconst : ∀ i, spiralRearr (fun _ : Fin (m + 1) => (1 : ℝ)) i = 1 := fun _ => rfl
      simp_rw [hconst, one_mul] at h1
      linarith
    have hlog_nn : 0 ≤ Real.log (capObj (genToeplitz x0 a π) v /
        capObj (genToeplitz x0 a 1) (spiralRearr v)) :=
      le_trans (div_nonneg htot_nn (le_of_lt hM)) hrat
    have hc1_pos : 0 < capObj (genToeplitz x0 a 1) (spiralRearr v) :=
      lt_of_lt_of_le (pow_pos hx0 _) (capObj_ge_diag_pow hx0 ha0 1 (spiralRearr_pos hv))
    have hc2_pos : 0 < capObj (genToeplitz x0 a π) v :=
      lt_of_lt_of_le (pow_pos hx0 _) (capObj_ge_diag_pow hx0 ha0 π hv)
    have hle_capObj : capObj (genToeplitz x0 a 1) (spiralRearr v) ≤ capObj (genToeplitz x0 a π) v := by
      have h1 : 1 ≤ capObj (genToeplitz x0 a π) v / capObj (genToeplitz x0 a 1) (spiralRearr v) := by
        rw [← Real.log_one] at hlog_nn
        exact (Real.log_le_log_iff zero_lt_one (div_pos hc2_pos hc1_pos)).mp hlog_nn
      exact (one_le_div hc1_pos).mp h1
    exact le_trans (csInf_le hbdd ⟨spiralRearr v, spiralRearr_pos hv, rfl⟩) hle_capObj

/-- Theorem A(2) (Quantitative Capacity Lower Bound for OEIS A374140):
For every `m ≥ 1`, every `π : Equiv.Perm (Fin m)`, and any symmetric Sinkhorn scaling `d` of `T(π)`,
`(quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤ Real.log (cap (toeplitzMatrix π) / cap (T0 m))`. -/
theorem log_cap_ratio_ge {m : ℕ} (hm : 1 ≤ m) (hHLP : HLP371 m)
    (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤
      Real.log (cap (toeplitzMatrix π) / cap (T0 m)) := by
  let a : Fin m → ℝ := fun k => (k.1 + 1 : ℝ)
  have hx0 : (0 : ℝ) < 1 := zero_lt_one
  have ha0 : ∀ k : Fin m, (1 : ℝ) ≤ a k := fun k => by
    unfold a; have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _; linarith
  have ha_mono : Monotone a := fun k₁ k₂ h => by
    unfold a; have : (k₁.1 : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast h
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hM : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hu_le : ∀ i : Fin (m + 1), ∑ j, genToeplitz 1 a π i j * d j ≤ 2 * (m : ℝ) := by
    intro i
    rw [← toeplitzMatrix_eq_genToeplitz]
    have hinv : ∑ j, toeplitzMatrix π i j * d j = (d i)⁻¹ := by
      have h := hd.2 i
      field_simp [ne_of_gt (hd.1 i)] at h ⊢
      linarith
    rw [hinv]
    have hlo := d_ge_inv_two_m hm π hd i
    have := (inv_le_inv₀ (hd.1 i) (inv_pos.mpr hM)).mpr hlo
    rwa [inv_inv] at this
  have hrat := log_capObj_ratio_ge_of_HLP hHLP hx0 ha0 ha_mono π hd.1 hM hu_le
  have hrow_mono : Monotone (rowSum (1 : Equiv.Perm (Fin m)) ∘ spiralPerm m) := by
    have heq : rowSum (1 : Equiv.Perm (Fin m)) ∘ spiralPerm m =
        fun t => ∑ j, genToeplitz 1 a 1 (spiralPerm m t) j * (1 : ℝ) := by
      ext t; unfold rowSum Function.comp
      rw [← toeplitzMatrix_eq_genToeplitz]
      simp
    rw [heq]
    exact genToeplitz_mul_spiralDec_mono ha0 ha_mono (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
  have hanti : AntivaryOn (rowSum (1 : Equiv.Perm (Fin m))) (spiralRearr d)
      ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
    intro i _ j _ hlt
    -- Since spiralRearr d i < spiralRearr d j, spiral rank of j < spiral rank of i
    have hrank_lt : ((spiralPerm m).symm j).1 < ((spiralPerm m).symm i).1 := by
      by_contra hge
      push Not at hge
      have := spiralRearr_comp_spiralPerm_antitone d hge
      simp only [Function.comp_apply, apply_symm_apply] at this
      linarith
    have hle := hrow_mono (le_of_lt hrank_lt)
    simpa [Function.comp_apply] using hle
  have hrearr : ∑ j : Fin (m + 1), rowSum (1 : Equiv.Perm (Fin m)) j * spiralRearr d j ≤
      ∑ j : Fin (m + 1), rowSum (1 : Equiv.Perm (Fin m)) j * d j := by
    have hperm : ∀ j, spiralRearr d ((spiralRearrPerm d).symm j) = d j := by
      intro j; rw [spiralRearr_eq_comp]; simp
    have h1 := hanti.sum_smul_le_sum_smul_comp_perm (σ := (spiralRearrPerm d).symm)
      (fun _ _ => Finset.mem_univ _)
    simp only [smul_eq_mul, hperm] at h1
    exact h1
  -- Lower bound total excess ∑ u - ∑ w ≥ (2 * m)⁻¹ * (2 * Δ(π))
  have hsum_u_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), genToeplitz 1 a π i j * d j) =
      ∑ j : Fin (m + 1), rowSum π j * d j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    unfold rowSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [← toeplitzMatrix_eq_genToeplitz, toeplitzMatrix_symm]
  have hsum_w_eq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), genToeplitz 1 a 1 i j * spiralRearr d j) =
      ∑ j : Fin (m + 1), rowSum (1 : Equiv.Perm (Fin m)) j * spiralRearr d j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    unfold rowSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [← toeplitzMatrix_eq_genToeplitz, toeplitzMatrix_symm]
  have hexcess : (2 * (m : ℝ))⁻¹ * (2 * (quadDisp π : ℝ)) ≤
      (∑ i, ∑ j, genToeplitz 1 a π i j * d j) -
      (∑ i, ∑ j, genToeplitz 1 a 1 i j * spiralRearr d j) := by
    rw [hsum_u_eq, hsum_w_eq]
    calc (2 * (m : ℝ))⁻¹ * (2 * (quadDisp π : ℝ))
        = (2 * (m : ℝ))⁻¹ * ∑ j : Fin (m + 1), (rowSum π j - rowSum 1 j) := by
          rw [sum_rowSum_sub_eq]
      _ = ∑ j : Fin (m + 1), (rowSum π j - rowSum 1 j) * (2 * (m : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ j : Fin (m + 1), (rowSum π j - rowSum 1 j) * d j := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (d_ge_inv_two_m hm π hd j)
            (sub_nonneg.mpr (rowSum_ge_rowSum_id π j))
      _ = (∑ j : Fin (m + 1), rowSum π j * d j) - ∑ j : Fin (m + 1), rowSum 1 j * d j := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (∑ j : Fin (m + 1), rowSum π j * d j) -
          ∑ j : Fin (m + 1), rowSum 1 j * spiralRearr d j := by linarith
  -- Compare capObj ratio with cap ratio
  have hcap_pi : cap (toeplitzMatrix π) = capObj (genToeplitz 1 a π) d := by
    rw [← toeplitzMatrix_eq_genToeplitz,
      cap_eq_prod_inv_sq (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd,
      capObj_eq_prod_inv_sq hd]
  have hcap_T0_le : cap (T0 m) ≤ capObj (genToeplitz 1 a 1) (spiralRearr d) := by
    unfold T0 cap
    rw [toeplitzMatrix_eq_genToeplitz]
    apply csInf_le
    · refine ⟨(1 : ℝ) ^ (m + 1), ?_⟩
      rintro y ⟨v, hv, rfl⟩
      exact capObj_ge_diag_pow hx0 ha0 1 hv
    · exact ⟨spiralRearr d, spiralRearr_pos hd.1, rfl⟩
  have hcap_T0_pos : 0 < cap (T0 m) := by
    have h1 : (1 : ℝ) ≤ cap (T0 m) := by
      unfold T0 cap
      rw [toeplitzMatrix_eq_genToeplitz]
      apply le_csInf
      · exact ⟨capObj (genToeplitz 1 a 1) (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
      · rintro y ⟨v, hv, rfl⟩
        simpa using capObj_ge_diag_pow hx0 ha0 1 hv
    linarith
  have hcap_pi_pos : 0 < cap (toeplitzMatrix π) := by
    rw [hcap_pi]
    exact lt_of_lt_of_le (by positivity) (capObj_ge_diag_pow hx0 ha0 π hd.1)
  have hcapObj_pos : 0 < capObj (genToeplitz 1 a 1) (spiralRearr d) :=
    lt_of_lt_of_le hcap_T0_pos hcap_T0_le
  have hlog_mono :
      Real.log (capObj (genToeplitz 1 a π) d / capObj (genToeplitz 1 a 1) (spiralRearr d)) ≤
      Real.log (cap (toeplitzMatrix π) / cap (T0 m)) := by
    rw [hcap_pi]
    apply Real.log_le_log (div_pos (by rwa [← hcap_pi]) hcapObj_pos)
    exact div_le_div_of_nonneg_left (le_of_lt (by rwa [← hcap_pi])) hcap_T0_pos hcap_T0_le
  have hcoef : (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) =
      ((2 * (m : ℝ))⁻¹ * (2 * (quadDisp π : ℝ))) / (2 * (m : ℝ)) := by
    field_simp
  rw [hcoef]
  exact le_trans (div_le_div_of_nonneg_right hexcess (le_of_lt hM)) (le_trans hrat hlog_mono)

end ToeplitzPerm
