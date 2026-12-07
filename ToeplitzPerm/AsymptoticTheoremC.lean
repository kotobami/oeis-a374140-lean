import ToeplitzPerm.CofactorContraction
import ToeplitzPerm.WickBound
import ToeplitzPerm.Conjecture
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiated Contraction, Diagonal Gap, and OEIS A374140 for `n ≥ 2^66`

This module proves `oeis_a374140_large_n`: for every integer `n ≥ N0_threshold = 2^66`,
`∀ π : Equiv.Perm (Fin (n - 1)), (T0Nat n).permanent ≤ (toeplitzMatrixNat π).permanent`.
This is the conclusion of Theorem 1.5 of the paper, in the non-strict form of the conjecture.

Contents:
1. Derivatives of permanents and cofactors (`hasDerivAt_submat_permanent`,
   `hasDerivAt_normCofactor_seg`, `differentiated_switching_identity`): derivatives of
   `perm(Q(t))`, `log perm(Q(t))`, `normCofactor (Q(t)) a b`, and of the logarithm of
   `exact_switching_identity` along `P(t) = P₀ + t • X`.
2. Lemma 6.4 of the paper (`lemma_6_3`): differentiated contraction along `s = T', ..., 0` with
   contraction factor `63 / 64`, giving `|Ldot (P(t)) X i j| ≤ 2^22 * s / n^2` and
   `|f''(t)| ≤ 2^31 * Δ / (n^2 * √n)`, followed by Rolle's theorem (Taylor order 2) to obtain
   `Real.log (perm(P(π)) / perm(P₀)) ≥ (∑_{i,j} X_{i,j} * (M(P₀)_{i,j} - 1)) - 2^30 * Δ / (n^2 * √n)`.
3. Lemma 7.1 of the paper (`lemma_6_4`): diagonal gap positivity
   `β_n(d) - β_n(d + 1) ≥ 1 / (2 * n^2) - 2^45 / n^3 ≥ 3 / (8 * n^2)` via `unimodal_autocorr_gap`,
   `d0_lipschitz`, `exact_switching_identity` on adjacent columns of `P₀`, and Lemma 6.3.
4. `oeis_a374140_large_n`: combines `global_regime_elimination_unconditional` (`Δ > 16 n^2`) with
   Lemma 5.2(vi), Lemma 6.4, `laplace_orthogonality`, Abel summation, and Lemma 7.1
   (`1 ≤ Δ ≤ 16 n^2`).

The names `lemma_6_3` and `lemma_6_4` follow an earlier numbering of the paper.
-/

open Finset BigOperators Matrix Equiv

namespace ToeplitzPerm

/-! ### 1. Calculus Helpers and Permanent / Cofactor Derivatives Along `P(t)` -/

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1.fun_add h2

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i t * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := h1.fun_mul h2
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne.symm
    have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [her, Finset.prod_insert hnot]
    ring

/-- Taylor's theorem of order 2 on `[0, 1]` via Rolle's theorem:
if `f` has derivative `f'` on `[0, 1]` and `f'` has derivative `f''` on `(0, 1)`, then
there exists `c ∈ (0, 1)` such that `f 1 - f 0 - f' 0 = (1 / 2) * f'' c`. -/
private lemma taylor_order2_unit {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, f 1 - f 0 - f' 0 = (1 / 2 : ℝ) * f'' c := by
  let K : ℝ := f 1 - f 0 - f' 0
  let G : ℝ → ℝ := fun x => f 1 - f x - (1 - x) * f' x - (1 - x) ^ 2 * K
  let G' : ℝ → ℝ := fun x => (1 - x) * (2 * K - f'' x)
  have hG_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (G' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * f' x) ((-1) * f' x + (1 - x) * f'' x) x :=
      h1.fun_mul (hf' x hx)
    have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 * K) ((2 * (1 - x) ^ (2 - 1) * (-1)) * K) x :=
      (h1.pow 2).mul_const K
    have h4 := (((hasDerivAt_const x (f 1)).fun_sub (hf x hx)).fun_sub h2).fun_sub h3
    convert h4 using 1
    dsimp [G']; ring
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    fun x hx => (hG_deriv x hx).continuousAt.continuousWithinAt
  have hG01 : G 0 = G 1 := by dsimp [G, K]; ring
  obtain ⟨c, hc, hGc⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1) hG_cont hG01
    (fun x hx => hG_deriv x (Set.Ioo_subset_Icc_self hx))
  have h1mc : 1 - c ≠ 0 := by linarith [hc.2]
  have hzero : 2 * K - f'' c = 0 := (mul_eq_zero.mp hGc).resolve_left h1mc
  exact ⟨c, hc, by dsimp [K] at hzero ⊢; linarith⟩

/-- First-order logarithmic permanent derivative functional:
`Rtilde Q Xsub := ∑ a, ∑ b, Xsub a b * normCofactor Q a b`. -/
noncomputable def Rtilde {k : ℕ} (Q Xsub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : ℝ :=
  ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), Xsub a b * normCofactor Q a b

/-- Logarithmic cofactor derivative along `Xsub`:
`Ldot Q Xsub a b := Rtilde (delRowCol Q a b) (delRowCol Xsub a b) - Rtilde Q Xsub`
for a `(k + 2) × (k + 2)` matrix `Q`. -/
noncomputable def Ldot {k : ℕ} (Q Xsub : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (a b : Fin (k + 2)) : ℝ :=
  Rtilde (delRowCol Q a b) (delRowCol Xsub a b) - Rtilde Q Xsub

lemma Rtilde_transpose {k : ℕ} (Q Xsub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Rtilde Qᵀ Xsubᵀ = Rtilde Q Xsub := by
  unfold Rtilde
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Matrix.transpose_apply, normCofactor_transpose]

lemma Ldot_transpose {k : ℕ} (Q Xsub : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (a b : Fin (k + 2)) :
    Ldot Qᵀ Xsubᵀ b a = Ldot Q Xsub a b := by
  unfold Ldot
  have hdelQ : delRowCol Qᵀ b a = (delRowCol Q a b)ᵀ := rfl
  have hdelX : delRowCol Xsubᵀ b a = (delRowCol Xsub a b)ᵀ := rfl
  rw [hdelQ, hdelX, Rtilde_transpose, Rtilde_transpose]

/-- Derivative of `t ↦ (Q0 + t • Xsub).permanent` equals
`∑ a, ∑ b, Xsub a b * (delRowCol (Q0 + t • Xsub) a b).permanent`. -/
lemma hasDerivAt_permanent_linear {k : ℕ} (Q0 Xsub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (t : ℝ) :
    HasDerivAt (fun x => (Matrix.of fun i j => Q0 i j + x * Xsub i j).permanent)
      (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        Xsub a b * (delRowCol (Matrix.of fun i j => Q0 i j + t * Xsub i j) a b).permanent) t := by
  let Q : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun x => Matrix.of fun i j => Q0 i j + x * Xsub i j
  have hterm : ∀ σ : Perm (Fin (k + 1)),
      HasDerivAt (fun x => ∏ j : Fin (k + 1), Q x (σ j) j)
        (∑ j : Fin (k + 1), Xsub (σ j) j * ∏ l ∈ Finset.univ.erase j, Q t (σ l) l) t := by
    intro σ
    exact hasDerivAt_finset_prod Finset.univ
      (fun j x => Q x (σ j) j) (fun j _ => Xsub (σ j) j) t
      (fun j _ => by
        have h := (hasDerivAt_const t (Q0 (σ j) j)).fun_add ((hasDerivAt_id' t).mul_const (Xsub (σ j) j))
        dsimp [Q]
        simpa only [Matrix.of_apply, zero_add, one_mul] using h)
  have hsum := hasDerivAt_finset_sum Finset.univ
    (fun σ x => ∏ j : Fin (k + 1), Q x (σ j) j)
    (fun σ => ∑ j : Fin (k + 1), Xsub (σ j) j * ∏ l ∈ Finset.univ.erase j, Q t (σ l) l)
    t (fun σ _ => hterm σ)
  have hfun : (fun x => (Matrix.of fun i j => Q0 i j + x * Xsub i j).permanent) =
      fun x => ∑ σ : Perm (Fin (k + 1)), ∏ j : Fin (k + 1), Q x (σ j) j := by
    funext x; rfl
  rw [hfun]
  convert hsum using 1
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (k + 1)) => σ b)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro a _
  rw [Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_bij (fun σ hσ => permFixingEquiv a b ⟨σ, (Finset.mem_filter.mp hσ).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; exact congrArg Subtype.val ((permFixingEquiv a b).injective heq)
  · intro τ _
    refine ⟨((permFixingEquiv a b).symm τ).1, ?_, (permFixingEquiv a b).apply_symm_apply τ⟩
    simp [((permFixingEquiv a b).symm τ).2]
  · intro σ hσ
    have hσb : σ b = a := (Finset.mem_filter.mp hσ).2
    congr 1
    · rw [hσb]
    refine Finset.prod_bij (fun l hl => succAboveInv b l (Finset.ne_of_mem_erase hl)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro l₁ hl₁ l₂ hl₂ heq
      have := congrArg b.succAbove heq
      rwa [succAbove_succAboveInv, succAbove_succAboveInv] at this
    · intro z _
      exact ⟨b.succAbove z, Finset.mem_erase.mpr ⟨Fin.succAbove_ne b z, Finset.mem_univ _⟩,
        succAboveInv_succAbove b z⟩
    · intro l hl
      have hne : l ≠ b := Finset.ne_of_mem_erase hl
      unfold delRowCol Matrix.submatrix
      dsimp [permFixingEquiv]
      rw [succAbove_succAboveInv, succAbove_succAboveInv]
      rfl

/-- Derivative of `t ↦ (Q0 + t • Xsub).permanent` written via `Rtilde`. -/
lemma hasDerivAt_permanent_linear_Rtilde {k : ℕ} (Q0 Xsub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    {t : ℝ} (hperm : (Matrix.of fun i j => Q0 i j + t * Xsub i j).permanent ≠ 0) :
    HasDerivAt (fun x => (Matrix.of fun i j => Q0 i j + x * Xsub i j).permanent)
      ((Matrix.of fun i j => Q0 i j + t * Xsub i j).permanent *
        Rtilde (Matrix.of fun i j => Q0 i j + t * Xsub i j) Xsub) t := by
  convert hasDerivAt_permanent_linear Q0 Xsub t using 1
  unfold Rtilde normCofactor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  field_simp [hperm]

/-- Derivative of `t ↦ Real.log (Q0 + t • Xsub).permanent` equals `Rtilde (Q(t)) Xsub`. -/
lemma hasDerivAt_log_permanent_linear {k : ℕ} (Q0 Xsub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    {t : ℝ} (hperm : (Matrix.of fun i j => Q0 i j + t * Xsub i j).permanent ≠ 0) :
    HasDerivAt (fun x => Real.log (Matrix.of fun i j => Q0 i j + x * Xsub i j).permanent)
      (Rtilde (Matrix.of fun i j => Q0 i j + t * Xsub i j) Xsub) t := by
  have h := (hasDerivAt_permanent_linear_Rtilde Q0 Xsub hperm).log hperm
  convert h using 1
  field_simp [hperm]

/-- Derivative of `t ↦ normCofactor (Q(t)) a b` equals `normCofactor (Q(t)) a b * Ldot (Q(t)) Xsub a b`. -/
lemma hasDerivAt_normCofactor_linear {k : ℕ} (Q0 Xsub : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (a b : Fin (k + 2)) {t : ℝ}
    (hperm : (Matrix.of fun i j => Q0 i j + t * Xsub i j).permanent ≠ 0)
    (hdel : (delRowCol (Matrix.of fun i j => Q0 i j + t * Xsub i j) a b).permanent ≠ 0) :
    HasDerivAt (fun x => normCofactor (Matrix.of fun i j => Q0 i j + x * Xsub i j) a b)
      (normCofactor (Matrix.of fun i j => Q0 i j + t * Xsub i j) a b *
        Ldot (Matrix.of fun i j => Q0 i j + t * Xsub i j) Xsub a b) t := by
  let Q : ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun x => Matrix.of fun i j => Q0 i j + x * Xsub i j
  have hnum : HasDerivAt (fun x => (delRowCol (Q x) a b).permanent)
      ((delRowCol (Q t) a b).permanent * Rtilde (delRowCol (Q t) a b) (delRowCol Xsub a b)) t :=
    hasDerivAt_permanent_linear_Rtilde (delRowCol Q0 a b) (delRowCol Xsub a b) hdel
  have hden : HasDerivAt (fun x => (Q x).permanent) ((Q t).permanent * Rtilde (Q t) Xsub) t :=
    hasDerivAt_permanent_linear_Rtilde Q0 Xsub hperm
  have hdiv := hnum.fun_div hden hperm
  have hfun : (fun x => normCofactor (Matrix.of fun i j => Q0 i j + x * Xsub i j) a b) =
      fun x => (delRowCol (Q x) a b).permanent / (Q x).permanent := rfl
  rw [hfun]
  convert hdiv using 1
  unfold normCofactor Ldot
  dsimp only [Q]
  field_simp [hperm]

/-- Derivative of `t ↦ Rtilde (Q(t)) Xsub` equals `∑ a, ∑ b, Xsub a b * M_{a,b} * Ldot_{a,b}`. -/
lemma hasDerivAt_Rtilde_linear {k : ℕ} (Q0 Xsub : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    {t : ℝ}
    (hperm : (Matrix.of fun i j => Q0 i j + t * Xsub i j).permanent ≠ 0)
    (hdel : ∀ a b : Fin (k + 2), (delRowCol (Matrix.of fun i j => Q0 i j + t * Xsub i j) a b).permanent ≠ 0) :
    HasDerivAt (fun x => Rtilde (Matrix.of fun i j => Q0 i j + x * Xsub i j) Xsub)
      (∑ a : Fin (k + 2), ∑ b : Fin (k + 2),
        Xsub a b * normCofactor (Matrix.of fun i j => Q0 i j + t * Xsub i j) a b *
          Ldot (Matrix.of fun i j => Q0 i j + t * Xsub i j) Xsub a b) t := by
  unfold Rtilde
  apply hasDerivAt_finset_sum; intro a _
  apply hasDerivAt_finset_sum; intro b _
  have h := (hasDerivAt_normCofactor_linear Q0 Xsub a b hperm (hdel a b)).const_mul (Xsub a b)
  convert h using 1; ring

/-- Differentiated Laplace identity along a row:
`∑ b, Q_{a, b} * M(Q)_{a, b} * Ldot Q Xsub a b = - ∑ b, Xsub a b * M(Q)_{a, b}`. -/
lemma sum_mul_normCofactor_Ldot_row {k : ℕ} (Q Xsub : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hQ_pos : ∀ i j, 0 < Q i j) (a : Fin (k + 2)) :
    ∑ b : Fin (k + 2), Q a b * normCofactor Q a b * Ldot Q Xsub a b =
      - ∑ b : Fin (k + 2), Xsub a b * normCofactor Q a b := by
  let Qt : ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun x => Matrix.of fun i j => Q i j + x * Xsub i j
  -- Near x = 0, all entries of Qt x are positive, so ∑_b Qt x a b * M(Qt x) a b = 1 identically near 0.
  have hcont : ∀ i j, ContinuousAt (fun x => Qt x i j) 0 := fun i j => by
    dsimp [Qt]; fun_prop
  have hpos_ev : ∀ᶠ x in nhds (0 : ℝ), ∀ i j : Fin (k + 2), 0 < Qt x i j := by
    have hfin : ∀ i j : Fin (k + 2), ∀ᶠ x in nhds (0 : ℝ), 0 < Qt x i j := fun i j =>
      (hcont i j).eventually (lt_mem_nhds (by simpa [Qt] using hQ_pos i j))
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hfin i j))
  have heq_ev : (fun x => ∑ b : Fin (k + 2), Qt x a b * normCofactor (Qt x) a b) =ᶠ[nhds 0]
      fun _ => (1 : ℝ) := by
    filter_upwards [hpos_ev] with x hx
    exact sum_mul_normCofactor_row (ne_of_gt (permanent_pos_of_pos hx)) a
  have hderiv0 : HasDerivAt (fun x => ∑ b : Fin (k + 2), Qt x a b * normCofactor (Qt x) a b) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq_ev
  have hQ0 : Qt 0 = Q := by ext i j; simp [Qt]
  have hperm0 : (Qt 0).permanent ≠ 0 := by rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos hQ_pos)
  have hdel0 : ∀ b, (delRowCol (Qt 0) a b).permanent ≠ 0 := fun b => by
    rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos (fun i j => hQ_pos _ _))
  have hderiv1 : HasDerivAt (fun x => ∑ b : Fin (k + 2), Qt x a b * normCofactor (Qt x) a b)
      (∑ b : Fin (k + 2), (Xsub a b * normCofactor Q a b + Q a b * (normCofactor Q a b * Ldot Q Xsub a b))) 0 := by
    apply hasDerivAt_finset_sum; intro b _
    have h1 : HasDerivAt (fun x => Qt x a b) (Xsub a b) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (Q a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (Xsub a b))
      dsimp [Qt]
      simpa only [Matrix.of_apply, zero_add, one_mul] using h
    have h2 := hasDerivAt_normCofactor_linear Q Xsub a b hperm0 (hdel0 b)
    have hmul := h1.fun_mul h2
    have hQ0' : (Matrix.of fun i j => Q i j + (0 : ℝ) * Xsub i j) = Q := by ext i j; simp
    simpa only [hQ0, hQ0'] using hmul
  have hzero := hderiv1.unique hderiv0
  rw [Finset.sum_add_distrib] at hzero
  have hassoc : ∑ b : Fin (k + 2), Q a b * (normCofactor Q a b * Ldot Q Xsub a b) =
      ∑ b : Fin (k + 2), Q a b * normCofactor Q a b * Ldot Q Xsub a b :=
    Finset.sum_congr rfl (fun b _ => by ring)
  linarith

set_option maxHeartbeats 600000 in
/-- Differentiated Switching Identity:
For any positive `(k + 3) × (k + 3)` matrix `Q` and perturbation `Xsub`, and any `a, b₁, b₂` (`b₁ ≠ b₂`):
letting `k' = succAboveInv b₂ b₁`, `m x = normCofactor (delRowCol Q a b₂) x k'`,
`Z₂ = ∑ x, Q (a.succAbove x) b₂ * m x`, `Z₁ = ∑ x, Q (a.succAbove x) b₁ * m x`,
`μ x = Q (a.succAbove x) b₂ * m x / Z₂`, `ν x = Q (a.succAbove x) b₁ * m x / Z₁`, and
`ℓdot x = Ldot (delRowCol Q a b₂) (delRowCol Xsub a b₂) x k'`:
`Ldot Q Xsub a b₁ - Ldot Q Xsub a b₂ = (∑ x, (μ x - ν x) * ℓdot x) + ((∑ x, Xsub (a.succAbove x) b₂ * m x) / Z₂ - (∑ x, Xsub (a.succAbove x) b₁ * m x) / Z₁)`. -/
theorem differentiated_switching_identity {k : ℕ}
    (Q Xsub : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hQ_pos : ∀ i j, 0 < Q i j)
    (a b₁ b₂ : Fin (k + 3)) (hbeq : b₂ ≠ b₁) :
    let k' : Fin (k + 2) := succAboveInv b₂ b₁ hbeq.symm
    let m : Fin (k + 2) → ℝ := fun x => normCofactor (delRowCol Q a b₂) x k'
    let Z₂ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₂ * m x
    let Z₁ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₁ * m x
    let μ : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₂ * m x / Z₂
    let ν : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₁ * m x / Z₁
    let ℓdot : Fin (k + 2) → ℝ := fun x => Ldot (delRowCol Q a b₂) (delRowCol Xsub a b₂) x k'
    Ldot Q Xsub a b₁ - Ldot Q Xsub a b₂ =
      (∑ x : Fin (k + 2), (μ x - ν x) * ℓdot x) +
      ((∑ x : Fin (k + 2), Xsub (a.succAbove x) b₂ * m x) / Z₂ -
       (∑ x : Fin (k + 2), Xsub (a.succAbove x) b₁ * m x) / Z₁) := by
  intro k' m Z₂ Z₁ μ ν ℓdot
  let Qt : ℝ → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun t => Matrix.of fun i j => Q i j + t * Xsub i j
  have hQ0 : Qt 0 = Q := by ext i j; simp [Qt]
  have hQ0' : (Matrix.of fun i j => Q i j + (0 : ℝ) * Xsub i j) = Q := by ext i j; simp
  have hpos_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ i j : Fin (k + 3), 0 < Qt t i j := by
    have hfin : ∀ i j : Fin (k + 3), ∀ᶠ t in nhds (0 : ℝ), 0 < Qt t i j := fun i j => by
      have hc : ContinuousAt (fun t => Qt t i j) 0 := by dsimp [Qt]; fun_prop
      exact hc.eventually (lt_mem_nhds (by simpa [Qt] using hQ_pos i j))
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hfin i j))
  let mt : ℝ → Fin (k + 2) → ℝ := fun t x => normCofactor (delRowCol (Qt t) a b₂) x k'
  let fL : ℝ → ℝ := fun t => Real.log (normCofactor (Qt t) a b₁) - Real.log (normCofactor (Qt t) a b₂)
  let fR : ℝ → ℝ := fun t =>
    Real.log (∑ x : Fin (k + 2), Qt t (a.succAbove x) b₂ * mt t x) -
    Real.log (∑ x : Fin (k + 2), Qt t (a.succAbove x) b₁ * mt t x)
  have heq_ev : fL =ᶠ[nhds 0] fR := by
    filter_upwards [hpos_ev] with t ht
    have hQpos_t : 0 < (Qt t).permanent := permanent_pos_of_pos ht
    have hdel2_t : 0 < (delRowCol (Qt t) a b₂).permanent := permanent_pos_of_pos (fun x y => ht _ _)
    have hsw := exact_switching_identity (Qt t) a b₂ b₁ hbeq (ne_of_gt hQpos_t) (ne_of_gt hdel2_t)
    dsimp only at hsw
    have hM1 : 0 < normCofactor (Qt t) a b₁ := normCofactor_pos_of_pos ht a b₁
    have hM2 : 0 < normCofactor (Qt t) a b₂ := normCofactor_pos_of_pos ht a b₂
    have hmt_pos : ∀ x, 0 < mt t x := fun x => normCofactor_pos_of_pos (fun u v => ht _ _) x k'
    have hZ2_pos : 0 < ∑ x : Fin (k + 2), Qt t (a.succAbove x) b₂ * mt t x :=
      Finset.sum_pos (fun x _ => mul_pos (ht _ _) (hmt_pos x)) Finset.univ_nonempty
    have hZ1_pos : 0 < ∑ x : Fin (k + 2), Qt t (a.succAbove x) b₁ * mt t x :=
      Finset.sum_pos (fun x _ => mul_pos (ht _ _) (hmt_pos x)) Finset.univ_nonempty
    dsimp [fL, fR]
    rw [← Real.log_div (ne_of_gt hM1) (ne_of_gt hM2),
      ← Real.log_div (ne_of_gt hZ2_pos) (ne_of_gt hZ1_pos), hsw]
  -- Derivative of fL at 0 is Ldot Q Xsub a b₁ - Ldot Q Xsub a b₂
  have hperm0 : (Qt 0).permanent ≠ 0 := by rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos hQ_pos)
  have hdel1_0 : (delRowCol (Qt 0) a b₁).permanent ≠ 0 := by rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos (fun x y => hQ_pos _ _))
  have hdel2_0 : (delRowCol (Qt 0) a b₂).permanent ≠ 0 := by rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos (fun x y => hQ_pos _ _))
  have hM1_ne : normCofactor (Qt 0) a b₁ ≠ 0 := by rw [hQ0]; exact ne_of_gt (normCofactor_pos_of_pos hQ_pos a b₁)
  have hM2_ne : normCofactor (Qt 0) a b₂ ≠ 0 := by rw [hQ0]; exact ne_of_gt (normCofactor_pos_of_pos hQ_pos a b₂)
  have hfL_deriv : HasDerivAt fL (Ldot Q Xsub a b₁ - Ldot Q Xsub a b₂) 0 := by
    have hd1 := (hasDerivAt_normCofactor_linear Q Xsub a b₁ hperm0 hdel1_0).log hM1_ne
    have hd2 := (hasDerivAt_normCofactor_linear Q Xsub a b₂ hperm0 hdel2_0).log hM2_ne
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    rw [hQ0']; field_simp [ne_of_gt (normCofactor_pos_of_pos hQ_pos a b₁),
      ne_of_gt (normCofactor_pos_of_pos hQ_pos a b₂)]
  -- Derivative of fR at 0
  have hdel2_del : ∀ x : Fin (k + 2), (delRowCol (delRowCol (Qt 0) a b₂) x k').permanent ≠ 0 := fun x => by
    rw [hQ0]; exact ne_of_gt (permanent_pos_of_pos (fun u v => hQ_pos _ _))
  have hmt_deriv : ∀ x : Fin (k + 2), HasDerivAt (fun t => mt t x) (m x * ℓdot x) 0 := by
    intro x
    have hdel0_eq : (Matrix.of fun i j => delRowCol Q a b₂ i j + (0 : ℝ) * delRowCol Xsub a b₂ i j) =
        delRowCol Q a b₂ := by ext i j; simp
    have hmt_eq : (fun t => mt t x) = fun t =>
        normCofactor (Matrix.of fun i j => delRowCol Q a b₂ i j + t * delRowCol Xsub a b₂ i j) x k' := by
      funext t; dsimp [mt, Qt, delRowCol]; congr 1
    have hval_eq : m x * ℓdot x =
        normCofactor (Matrix.of fun i j => delRowCol Q a b₂ i j + (0 : ℝ) * delRowCol Xsub a b₂ i j) x k' *
          Ldot (Matrix.of fun i j => delRowCol Q a b₂ i j + (0 : ℝ) * delRowCol Xsub a b₂ i j) (delRowCol Xsub a b₂) x k' := by
      rw [hdel0_eq]
    rw [hmt_eq, hval_eq]
    exact hasDerivAt_normCofactor_linear (delRowCol Q a b₂) (delRowCol Xsub a b₂) x k'
      (by rw [hdel0_eq]; rw [hQ0] at hdel2_0; exact hdel2_0)
      (by rw [hdel0_eq]; have hx := hdel2_del x; rw [hQ0] at hx; exact hx)
  have hZ2_pos : 0 < Z₂ := Finset.sum_pos (fun x _ => mul_pos (hQ_pos _ _) (normCofactor_pos_of_pos (fun u v => hQ_pos _ _) x k')) Finset.univ_nonempty
  have hZ1_pos : 0 < Z₁ := Finset.sum_pos (fun x _ => mul_pos (hQ_pos _ _) (normCofactor_pos_of_pos (fun u v => hQ_pos _ _) x k')) Finset.univ_nonempty
  have hsum_deriv : ∀ b : Fin (k + 3),
      HasDerivAt (fun t => ∑ x : Fin (k + 2), Qt t (a.succAbove x) b * mt t x)
        (∑ x : Fin (k + 2), (Xsub (a.succAbove x) b * m x + Q (a.succAbove x) b * (m x * ℓdot x))) 0 := by
    intro b
    apply hasDerivAt_finset_sum; intro x _
    have h1 : HasDerivAt (fun t => Qt t (a.succAbove x) b) (Xsub (a.succAbove x) b) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (Q (a.succAbove x) b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (Xsub (a.succAbove x) b))
      dsimp [Qt]
      simpa only [Matrix.of_apply, zero_add, one_mul] using h
    have hmul := h1.fun_mul (hmt_deriv x)
    have hmt0 : mt 0 x = m x := by dsimp [mt, m]; rw [hQ0]
    simpa only [hQ0, hmt0] using hmul
  have hlog2 : HasDerivAt (fun t => Real.log (∑ x : Fin (k + 2), Qt t (a.succAbove x) b₂ * mt t x))
      ((∑ x : Fin (k + 2), (Xsub (a.succAbove x) b₂ * m x + Q (a.succAbove x) b₂ * (m x * ℓdot x))) / Z₂) 0 := by
    have hval : ∑ x : Fin (k + 2), Qt 0 (a.succAbove x) b₂ * mt 0 x = Z₂ := by
      apply Finset.sum_congr rfl; intro x _; dsimp only [mt, m]; rw [hQ0]
    have h := (hsum_deriv b₂).log (by rw [hval]; exact ne_of_gt hZ2_pos)
    rwa [hval] at h
  have hlog1 : HasDerivAt (fun t => Real.log (∑ x : Fin (k + 2), Qt t (a.succAbove x) b₁ * mt t x))
      ((∑ x : Fin (k + 2), (Xsub (a.succAbove x) b₁ * m x + Q (a.succAbove x) b₁ * (m x * ℓdot x))) / Z₁) 0 := by
    have hval : ∑ x : Fin (k + 2), Qt 0 (a.succAbove x) b₁ * mt 0 x = Z₁ := by
      apply Finset.sum_congr rfl; intro x _; dsimp only [mt, m]; rw [hQ0]
    have h := (hsum_deriv b₁).log (by rw [hval]; exact ne_of_gt hZ1_pos)
    rwa [hval] at h
  have hfR_deriv := hlog2.fun_sub hlog1
  have heq := (hfL_deriv.congr_of_eventuallyEq heq_ev.symm).unique hfR_deriv
  rw [heq]
  simp_rw [Finset.sum_add_distrib, add_div]
  have hμ_sum : (∑ x : Fin (k + 2), Q (a.succAbove x) b₂ * (m x * ℓdot x)) / Z₂ =
      ∑ x : Fin (k + 2), μ x * ℓdot x := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; dsimp [μ]; ring
  have hν_sum : (∑ x : Fin (k + 2), Q (a.succAbove x) b₁ * (m x * ℓdot x)) / Z₁ =
      ∑ x : Fin (k + 2), ν x * ℓdot x := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; dsimp [ν]; ring
  rw [hμ_sum, hν_sum]
  have hsub_sum : (∑ x : Fin (k + 2), μ x * ℓdot x) - (∑ x : Fin (k + 2), ν x * ℓdot x) =
      ∑ x : Fin (k + 2), (μ x - ν x) * ℓdot x := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring
  linarith

/-! ### 2. Lemma 6.4: Differentiated Contraction Along `P(t)` -/

/-- For any two probability distributions `μ, ν` on `Fin n` and any real vector `ℓ` with
oscillation `∀ x y, |ℓ x - ℓ y| ≤ ω`, `|∑ x, (μ x - ν x) * ℓ x| ≤ ((1 / 2) * ∑ x, |μ x - ν x|) * ω`. -/
private lemma abs_sum_sub_prob_mul_le {k : ℕ} (μ ν ℓ : Fin (k + 1) → ℝ)
    (hμ : ∑ x, μ x = 1) (hν : ∑ x, ν x = 1)
    {ω : ℝ} (hω : ∀ x y : Fin (k + 1), |ℓ x - ℓ y| ≤ ω) :
    |∑ x : Fin (k + 1), (μ x - ν x) * ℓ x| ≤ ((1 / 2 : ℝ) * ∑ x : Fin (k + 1), |μ x - ν x|) * ω := by
  obtain ⟨x_min, _, hx_min⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ ℓ Finset.univ_nonempty
  let mid : ℝ := (ℓ x_min + ℓ x_max) / 2
  have hosc : ℓ x_max - ℓ x_min ≤ ω := by
    have := hω x_max x_min
    have hge : ℓ x_min ≤ ℓ x_max := hx_max x_min (Finset.mem_univ _)
    rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at this
  have hcent : ∀ x : Fin (k + 1), |ℓ x - mid| ≤ ω / 2 := by
    intro x
    have hlo := hx_min x (Finset.mem_univ _)
    have hhi := hx_max x (Finset.mem_univ _)
    rw [abs_le]; constructor <;> dsimp [mid] <;> linarith
  have hshift : ∑ x : Fin (k + 1), (μ x - ν x) * ℓ x =
      ∑ x : Fin (k + 1), (μ x - ν x) * (ℓ x - mid) := by
    have hzero : ∑ x : Fin (k + 1), (μ x - ν x) * mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ, hν, sub_self, zero_mul]
    have hsub : ∑ x : Fin (k + 1), (μ x - ν x) * (ℓ x - mid) =
        (∑ x, (μ x - ν x) * ℓ x) - (∑ x, (μ x - ν x) * mid) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    linarith
  rw [hshift]
  calc |∑ x, (μ x - ν x) * (ℓ x - mid)|
      ≤ ∑ x, |(μ x - ν x) * (ℓ x - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |μ x - ν x| * |ℓ x - mid| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
    _ ≤ ∑ x, |μ x - ν x| * (ω / 2) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcent x) (abs_nonneg _))
    _ = ((1 / 2 : ℝ) * ∑ x, |μ x - ν x|) * ω := by rw [← Finset.sum_mul]; ring

/-- One-step differentiated contraction: under `IsRegularDS P` and the `X` bounds from Lemma 5.2(iv),
if `|Ldot Q' X' a b₁ - Ldot Q' X' a b₂| ≤ ω` at size `k + 2` (`s_del + 1 ≤ T'`), then
`|Ldot Q X a b₁ - Ldot Q X a b₂| ≤ (63 / 64) * ω + 512 * (s_del + 1) * s / n^2` at size `k + 3`. -/
private lemma one_step_Ldot_contraction {n k : ℕ} (hn : N0_threshold ≤ n)
    (hk : k + 3 ≤ n) (hs_del : n - (k + 3) ≤ depthT' n)
    {P X : Matrix (Fin n) (Fin n) ℝ} (hP : IsRegularDS P)
    (hX_symm : ∀ i j, X i j = X j i)
    (hX_col0 : ∀ j, ∑ i : Fin n, X i j = 0)
    {s : ℝ} (hs_pos : 0 < s)
    (hX_inf : ∀ i j, |X i j| ≤ 128 * s / (n : ℝ) ^ 2)
    (hX_col1 : ∀ j, ∑ i : Fin n, |X i j| ≤ 4096 * s / ((n : ℝ) * Real.sqrt (n : ℝ)))
    {ω : ℝ} (hω_nn : 0 ≤ ω)
    (hnext : ∀ (r' c' : Fin (k + 2) → Fin n), Function.Injective r' → Function.Injective c' →
      ∀ a b₁ b₂ : Fin (k + 2),
        |Ldot (submat P r' c') (submat X r' c') a b₁ -
         Ldot (submat P r' c') (submat X r' c') a b₂| ≤ ω) :
    ∀ (r c : Fin (k + 3) → Fin n), Function.Injective r → Function.Injective c →
      ∀ a b₁ b₂ : Fin (k + 3),
        |Ldot (submat P r c) (submat X r c) a b₁ - Ldot (submat P r c) (submat X r c) a b₂| ≤
          (63 / 64 : ℝ) * ω + 512 * ((n - (k + 3) + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
  intro r c hr hc a b₁ b₂
  let sdel : ℕ := n - (k + 3)
  have hT3 := depthT3_small hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by unfold N0_threshold at hn; positivity
  have hq_ge : (2 ^ 33 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hN : (2 ^ 66 : ℝ) ≤ (n : ℝ) := by unfold N0_threshold at hn; exact_mod_cast hn
    linarith [show ((2 ^ 33 : ℝ)) ^ 2 = 2 ^ 66 by norm_num]
  have hq_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  by_cases hbeq : b₁ = b₂
  · subst hbeq; simp only [sub_self, abs_zero]
    positivity
  · have hjne : b₂ ≠ b₁ := Ne.symm hbeq
    let Q := submat P r c
    let Xsub := submat X r c
    have hQ_pos : ∀ x y, 0 < Q x y := fun x y => hP.1 _ _
    have hdiff := differentiated_switching_identity Q Xsub hQ_pos a b₁ b₂ hjne
    dsimp only at hdiff
    let k' : Fin (k + 2) := succAboveInv b₂ b₁ hjne.symm
    let m : Fin (k + 2) → ℝ := fun x => normCofactor (delRowCol Q a b₂) x k'
    let Z₂ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₂ * m x
    let Z₁ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₁ * m x
    let μ : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₂ * m x / Z₂
    let ν : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₁ * m x / Z₁
    let ℓdot : Fin (k + 2) → ℝ := fun x => Ldot (delRowCol Q a b₂) (delRowCol Xsub a b₂) x k'
    -- Lemma 6.3 on delRowCol Q a b₂ (size k + 2, sdel + 1 ≤ T' + 1)
    have h62 := cofactor_contraction_bound (n := n) (k := k + 1) hn (by omega)
      (by omega) hP (r ∘ a.succAbove) (c ∘ b₂.succAbove)
      (hr.comp Fin.succAbove_right_injective) (hc.comp Fin.succAbove_right_injective)
    dsimp only at h62
    have hs1_eq : n - (k + 1 + 1) = sdel + 1 := by dsimp [sdel]; omega
    let εm : ℝ := 2 ^ 22 * ((sdel + 2 : ℕ) : ℝ) / (n : ℝ)
    have hεm_tiny : εm ≤ 1 / 2 ^ 20 := by
      have hs_le : 2 ^ 44 * (sdel + 2) ≤ n := by unfold depthT3 at hT3; dsimp [sdel] at hs_del ⊢; omega
      have hR : (2 ^ 44 : ℝ) * ((sdel + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      dsimp [εm]; rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
    have hm_bounds : ∀ x : Fin (k + 2), (15 / 16 : ℝ) ≤ m x ∧ m x ≤ 17 / 16 := fun x => h62.2.2 x k'
    have hm_ratio : ∀ x₁ x₂ : Fin (k + 2), m x₁ / m x₂ ≤ 1 + εm := by
      intro x₁ x₂
      have h := h62.2.1 x₁ x₂ k'
      change m x₁ / m x₂ ≤ _ at h
      have hs2 : sdel + 1 + 1 = sdel + 2 := by omega
      simpa only [hs1_eq, hs2, εm] using h
    have hm_pos : ∀ x, 0 < m x := fun x => by linarith [(hm_bounds x).1]
    -- Column mass bounds for rsub = r ∘ a.succAbove
    let rsub : Fin (k + 2) → Fin n := r ∘ a.succAbove
    have hrsub_inj : Function.Injective rsub := hr.comp Fin.succAbove_right_injective
    let δ : ℝ := 64 * ((sdel + 1 : ℕ) : ℝ) / (n : ℝ)
    have hδ_tiny : δ ≤ 1 / 2 ^ 36 := by
      have hs_le : 2 ^ 44 * (sdel + 1) ≤ n := by unfold depthT3 at hT3; dsimp [sdel] at hs_del ⊢; omega
      have hR : (2 ^ 44 : ℝ) * ((sdel + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      dsimp [δ]; rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
    have hmass : ∀ col : Fin n, 1 - δ ≤ ∑ x : Fin (k + 2), P (rsub x) col ∧
        ∑ x : Fin (k + 2), P (rsub x) col ≤ 1 := by
      intro col
      let img := Finset.univ.image rsub
      have hsum_img : ∑ x : Fin (k + 2), P (rsub x) col = ∑ i ∈ img, P i col :=
        (Finset.sum_image (f := fun i : Fin n => P i col) (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
      rw [hsum_img]
      have hcompl : ∑ i ∈ img, P i col + ∑ i ∈ Finset.univ \ img, P i col = 1 := by
        rw [← Finset.compl_eq_univ_sdiff]
        exact (Finset.sum_add_sum_compl img (fun i => P i col)).trans (hP.2.2.2.1 col)
      have hcard : (Finset.univ \ img).card = sdel + 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hrsub_inj, Finset.card_univ, Fintype.card_fin]
        dsimp [sdel]; omega
      have hle : ∑ i ∈ Finset.univ \ img, P i col ≤ δ := by
        calc ∑ i ∈ Finset.univ \ img, P i col
            ≤ ∑ _i ∈ Finset.univ \ img, (64 / (n : ℝ)) := Finset.sum_le_sum (fun i _ => hP.2.2.2.2.1 i col)
          _ = δ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; dsimp [δ]; ring
      have hnn : 0 ≤ ∑ i ∈ Finset.univ \ img, P i col :=
        Finset.sum_nonneg (fun i _ => le_of_lt (hP.1 i col))
      exact ⟨by linarith, by linarith⟩
    let S₂ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₂
    let S₁ : ℝ := ∑ x : Fin (k + 2), Q (a.succAbove x) b₁
    have hS₂ : 1 - δ ≤ S₂ ∧ S₂ ≤ 1 := hmass (c b₂)
    have hS₁ : 1 - δ ≤ S₁ ∧ S₁ ≤ 1 := hmass (c b₁)
    have hS₂_pos : 0 < S₂ := by linarith [hS₂.1]
    have hS₁_pos : 0 < S₁ := by linarith [hS₁.1]
    have hZ₂_ge : (7 / 8 : ℝ) ≤ Z₂ := by
      have h1 : (15 / 16 : ℝ) * S₂ ≤ Z₂ := by
        dsimp [Z₂, S₂]; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm_bounds x).1 (le_of_lt (hQ_pos _ _))
      linarith [hS₂.1]
    have hZ₁_ge : (7 / 8 : ℝ) ≤ Z₁ := by
      have h1 : (15 / 16 : ℝ) * S₁ ≤ Z₁ := by
        dsimp [Z₁, S₁]; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm_bounds x).1 (le_of_lt (hQ_pos _ _))
      linarith [hS₁.1]
    have hZ₂_pos : 0 < Z₂ := by linarith
    have hZ₁_pos : 0 < Z₁ := by linarith
    -- Part 1: Transport term |∑ (μ x - ν x) * ℓdot x| ≤ (63 / 64) * ω
    have hμ_sum : ∑ x, μ x = 1 := by dsimp [μ]; rw [← Finset.sum_div, div_self (ne_of_gt hZ₂_pos)]
    have hν_sum : ∑ x, ν x = 1 := by dsimp [ν]; rw [← Finset.sum_div, div_self (ne_of_gt hZ₁_pos)]
    have hℓ_osc : ∀ x₁ x₂ : Fin (k + 2), |ℓdot x₁ - ℓdot x₂| ≤ ω := by
      intro x₁ x₂
      have htr : ℓdot x₁ - ℓdot x₂ =
          Ldot (submat P (c ∘ b₂.succAbove) (r ∘ a.succAbove))
               (submat X (c ∘ b₂.succAbove) (r ∘ a.succAbove)) k' x₁ -
          Ldot (submat P (c ∘ b₂.succAbove) (r ∘ a.succAbove))
               (submat X (c ∘ b₂.succAbove) (r ∘ a.succAbove)) k' x₂ := by
        dsimp [ℓdot, Q, Xsub]
        rw [delRowCol_submat, delRowCol_submat,
          ← submat_transpose_of_symm hP.2.1, ← submat_transpose_of_symm hX_symm,
          Ldot_transpose, Ldot_transpose]
      rw [htr]
      exact hnext (c ∘ b₂.succAbove) (r ∘ a.succAbove)
        (hc.comp Fin.succAbove_right_injective) (hr.comp Fin.succAbove_right_injective) k' x₁ x₂
    -- Compare μ to p = u / S₂ and ν to q = v / S₁ to get TV(μ, ν) ≤ 63 / 64
    have htv_μν : (1 / 2 : ℝ) * ∑ x : Fin (k + 2), |μ x - ν x| ≤ 63 / 64 := by
      let p : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₂ / S₂
      let q : Fin (k + 2) → ℝ := fun x => Q (a.succAbove x) b₁ / S₁
      have hp_sum : ∑ x, p x = 1 := by dsimp [p]; rw [← Finset.sum_div, div_self (ne_of_gt hS₂_pos)]
      have hq_sum : ∑ x, q x = 1 := by dsimp [q]; rw [← Finset.sum_div, div_self (ne_of_gt hS₁_pos)]
      have hdist_prob : ∀ (w : Fin (k + 2) → ℝ) (hw : ∀ x, 0 < w x),
          let Sw := ∑ x, w x
          let Zw := ∑ x, w x * m x
          ∑ x, |w x * m x / Zw - w x / Sw| ≤ εm := by
        intro w hw Sw Zw
        have hSw_pos : 0 < Sw := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
        have hZw_pos : 0 < Zw := Finset.sum_pos (fun x _ => mul_pos (hw x) (hm_pos x)) Finset.univ_nonempty
        obtain ⟨xmin, _, hxmin⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
        obtain ⟨xmax, _, hxmax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
        have hZw_lo : Sw * m xmin ≤ Zw := by
          dsimp [Sw, Zw]; rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hxmin x (Finset.mem_univ _)) (le_of_lt (hw x)))
        have hZw_hi : Zw ≤ Sw * m xmax := by
          dsimp [Sw, Zw]; rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hxmax x (Finset.mem_univ _)) (le_of_lt (hw x)))
        have hm_mm : m xmax ≤ (1 + εm) * m xmin := by
          have := hm_ratio xmax xmin; rwa [div_le_iff₀ (hm_pos xmin)] at this
        have hpt : ∀ x, |w x * m x / Zw - w x / Sw| ≤ εm * (w x / Sw) := by
          intro x
          have h1 : w x * m x / Zw - w x / Sw = (w x / Sw) * (Sw * m x / Zw - 1) := by
            field_simp [ne_of_gt hSw_pos, ne_of_gt hZw_pos]
          rw [h1, abs_mul, abs_of_pos (div_pos (hw x) hSw_pos), mul_comm (w x / Sw)]
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (div_pos (hw x) hSw_pos))
          rw [abs_le]
          have hub : Sw * m x / Zw ≤ 1 + εm := by
            rw [div_le_iff₀ hZw_pos]
            calc Sw * m x ≤ Sw * m xmax := mul_le_mul_of_nonneg_left (hxmax x (Finset.mem_univ _)) (le_of_lt hSw_pos)
              _ ≤ Sw * ((1 + εm) * m xmin) := mul_le_mul_of_nonneg_left hm_mm (le_of_lt hSw_pos)
              _ = (1 + εm) * (Sw * m xmin) := by ring
              _ ≤ (1 + εm) * Zw := mul_le_mul_of_nonneg_left hZw_lo (by positivity)
          have hlb : 1 - εm ≤ Sw * m x / Zw := by
            rw [le_div_iff₀ hZw_pos]
            have h1e : (1 - εm) * (1 + εm) ≤ 1 := by
              have : (1 - εm) * (1 + εm) = 1 - εm ^ 2 := by ring
              linarith [sq_nonneg εm]
            calc (1 - εm) * Zw ≤ (1 - εm) * (Sw * m xmax) :=
                  mul_le_mul_of_nonneg_left hZw_hi (by linarith)
              _ ≤ (1 - εm) * (Sw * ((1 + εm) * m xmin)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_mm (le_of_lt hSw_pos)) (by linarith)
              _ = ((1 - εm) * (1 + εm)) * (Sw * m xmin) := by ring
              _ ≤ 1 * (Sw * m xmin) := mul_le_mul_of_nonneg_right h1e (mul_nonneg (le_of_lt hSw_pos) (le_of_lt (hm_pos xmin)))
              _ = Sw * m xmin := one_mul _
              _ ≤ Sw * m x := mul_le_mul_of_nonneg_left (hxmin x (Finset.mem_univ _)) (le_of_lt hSw_pos)
          exact ⟨by linarith, by linarith⟩
        calc ∑ x, |w x * m x / Zw - w x / Sw|
            ≤ ∑ x, εm * (w x / Sw) := Finset.sum_le_sum (fun x _ => hpt x)
          _ = εm * ∑ x, w x / Sw := (Finset.mul_sum _ _ _).symm
          _ = εm * 1 := by rw [← Finset.sum_div, div_self (ne_of_gt hSw_pos)]
          _ = εm := mul_one _
      have hμp : ∑ x, |μ x - p x| ≤ εm := hdist_prob (fun x => Q (a.succAbove x) b₂) (fun x => hQ_pos _ _)
      have hνq : ∑ x, |ν x - q x| ≤ εm := hdist_prob (fun x => Q (a.succAbove x) b₁) (fun x => hQ_pos _ _)
      have hpq : ∑ x : Fin (k + 2), |p x - q x| ≤ 2 * (251 / 256 : ℝ) + 2 * δ := by
        have hpt : ∀ x : Fin (k + 2), |p x - q x| ≤
            |Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁| +
            Q (a.succAbove x) b₂ * (1 / S₂ - 1) + Q (a.succAbove x) b₁ * (1 / S₁ - 1) := by
          intro x
          have heq : p x - q x = (Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁) +
              Q (a.succAbove x) b₂ * (1 / S₂ - 1) + (-(Q (a.succAbove x) b₁ * (1 / S₁ - 1))) := by
            dsimp [p, q]; field_simp [ne_of_gt hS₂_pos, ne_of_gt hS₁_pos]; ring
          rw [heq]
          have h1 : 0 ≤ Q (a.succAbove x) b₂ * (1 / S₂ - 1) :=
            mul_nonneg (le_of_lt (hQ_pos _ _)) (by linarith [(one_le_div hS₂_pos).mpr hS₂.2])
          have h2 : 0 ≤ Q (a.succAbove x) b₁ * (1 / S₁ - 1) :=
            mul_nonneg (le_of_lt (hQ_pos _ _)) (by linarith [(one_le_div hS₁_pos).mpr hS₁.2])
          have htri := le_trans
            (abs_add_le ((Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁) + Q (a.succAbove x) b₂ * (1 / S₂ - 1))
              (-(Q (a.succAbove x) b₁ * (1 / S₁ - 1))))
            (add_le_add (abs_add_le (Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁)
              (Q (a.succAbove x) b₂ * (1 / S₂ - 1))) le_rfl)
          rw [abs_neg, abs_of_nonneg h1, abs_of_nonneg h2] at htri
          exact htri
        have huv : ∑ x : Fin (k + 2), |Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁| ≤ 2 * (251 / 256 : ℝ) := by
          have himg : ∑ x : Fin (k + 2), |Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁| =
              ∑ i ∈ Finset.univ.image rsub, |P i (c b₂) - P i (c b₁)| :=
            (Finset.sum_image (f := fun i : Fin n => |P i (c b₂) - P i (c b₁)|)
              (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
          rw [himg]
          have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image rsub)
            (f := fun i : Fin n => |P i (c b₂) - P i (c b₁)|) (fun _ => abs_nonneg _)
          have htvP := hP.2.2.2.2.2.1 (c b₂) (c b₁)
          unfold colTV at htvP; linarith
        calc ∑ x, |p x - q x|
            ≤ ∑ x, (|Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁| +
                Q (a.succAbove x) b₂ * (1 / S₂ - 1) + Q (a.succAbove x) b₁ * (1 / S₁ - 1)) :=
              Finset.sum_le_sum (fun x _ => hpt x)
          _ = (∑ x, |Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁|) + S₂ * (1 / S₂ - 1) + S₁ * (1 / S₁ - 1) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          _ = (∑ x, |Q (a.succAbove x) b₂ - Q (a.succAbove x) b₁|) + (1 - S₂) + (1 - S₁) := by
              field_simp [ne_of_gt hS₂_pos, ne_of_gt hS₁_pos]
          _ ≤ 2 * (251 / 256 : ℝ) + 2 * δ := by linarith [hS₂.1, hS₁.1]
      have htri : ∑ x, |μ x - ν x| ≤ (∑ x, |μ x - p x|) + (∑ x, |p x - q x|) + (∑ x, |ν x - q x|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro x _
        have h1 : μ x - ν x = (μ x - p x) + (p x - q x) + (q x - ν x) := by ring
        rw [h1, abs_sub_comm (ν x) (q x)]
        exact le_trans (abs_add_le ((μ x - p x) + (p x - q x)) (q x - ν x))
          (add_le_add (abs_add_le (μ x - p x) (p x - q x)) le_rfl)
      linarith
    have htrans : |∑ x : Fin (k + 2), (μ x - ν x) * ℓdot x| ≤ (63 / 64 : ℝ) * ω :=
      le_trans (abs_sum_sub_prob_mul_le μ ν ℓdot hμ_sum hν_sum hℓ_osc)
        (mul_le_mul_of_nonneg_right htv_μν hω_nn)
    -- Part 2: Forcing term bound for any column col ∈ {c b₂, c b₁}
    have hforce_col : ∀ b : Fin (k + 3),
        |∑ x : Fin (k + 2), Xsub (a.succAbove x) b * m x| ≤
          144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
      intro b
      let x0 : Fin (k + 2) := ⟨0, Nat.succ_pos _⟩
      let m0 : ℝ := m x0
      have hm0_hi : m0 ≤ 17 / 16 := (hm_bounds x0).2
      have hm_diff : ∀ x : Fin (k + 2), |m x - m0| ≤ (17 / 16 : ℝ) * εm := by
        intro x
        have h1 : m x - m0 ≤ εm * m0 := by
          have := hm_ratio x x0; rw [div_le_iff₀ (hm_pos x0)] at this; linarith
        have h2 : m0 - m x ≤ εm * m x := by
          have := hm_ratio x0 x; rw [div_le_iff₀ (hm_pos x)] at this; linarith
        have hε_nn : 0 ≤ εm := by positivity
        have hm1 := mul_le_mul_of_nonneg_left hm0_hi hε_nn
        have hm2 := mul_le_mul_of_nonneg_left (hm_bounds x).2 hε_nn
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hsplit : ∑ x : Fin (k + 2), Xsub (a.succAbove x) b * m x =
          m0 * (∑ x : Fin (k + 2), Xsub (a.succAbove x) b) +
          ∑ x : Fin (k + 2), Xsub (a.succAbove x) b * (m x - m0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hsplit]
      -- Piece 1: |m0 * ∑_x X (rsub x) (c b)| ≤ 136 * (sdel + 1) * s / n^2
      have hP1 : |m0 * ∑ x : Fin (k + 2), Xsub (a.succAbove x) b| ≤
          136 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
        let img := Finset.univ.image rsub
        have hsum_img : ∑ x : Fin (k + 2), Xsub (a.succAbove x) b = ∑ i ∈ img, X i (c b) :=
          (Finset.sum_image (f := fun i : Fin n => X i (c b)) (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
        have hcompl0 : ∑ i ∈ img, X i (c b) + ∑ i ∈ Finset.univ \ img, X i (c b) = 0 := by
          rw [← Finset.compl_eq_univ_sdiff]
          exact (Finset.sum_add_sum_compl img (fun i => X i (c b))).trans (hX_col0 (c b))
        have hneg : ∑ x : Fin (k + 2), Xsub (a.succAbove x) b = - ∑ i ∈ Finset.univ \ img, X i (c b) := by
          linarith
        have hcard : (Finset.univ \ img).card = sdel + 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ hrsub_inj, Finset.card_univ, Fintype.card_fin]
          dsimp [sdel]; omega
        have habs_sum : |∑ x : Fin (k + 2), Xsub (a.succAbove x) b| ≤
            ((sdel + 1 : ℕ) : ℝ) * (128 * s / (n : ℝ) ^ 2) := by
          rw [hneg, abs_neg]
          calc |∑ i ∈ Finset.univ \ img, X i (c b)|
              ≤ ∑ i ∈ Finset.univ \ img, |X i (c b)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.univ \ img, (128 * s / (n : ℝ) ^ 2) :=
                Finset.sum_le_sum (fun i _ => hX_inf i (c b))
            _ = ((sdel + 1 : ℕ) : ℝ) * (128 * s / (n : ℝ) ^ 2) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
        rw [abs_mul, abs_of_pos (hm_pos x0)]
        calc m0 * |∑ x, Xsub (a.succAbove x) b|
            ≤ (17 / 16 : ℝ) * (((sdel + 1 : ℕ) : ℝ) * (128 * s / (n : ℝ) ^ 2)) :=
              mul_le_mul hm0_hi habs_sum (abs_nonneg _) (by positivity)
          _ = 136 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by ring
      -- Piece 2: |∑_x X (rsub x) (c b) * (m x - m0)| ≤ 8 * (sdel + 1) * s / n^2
      have hP2 : |∑ x : Fin (k + 2), Xsub (a.succAbove x) b * (m x - m0)| ≤
          8 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
        have hX1 : ∑ x : Fin (k + 2), |Xsub (a.succAbove x) b| ≤
            4096 * s / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          have himg : ∑ x : Fin (k + 2), |Xsub (a.succAbove x) b| =
              ∑ i ∈ Finset.univ.image rsub, |X i (c b)| :=
            (Finset.sum_image (f := fun i : Fin n => |X i (c b)|)
              (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
          rw [himg]
          exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)) (hX_col1 (c b))
        have hcoef : (4096 * (17 / 16) * 2 ^ 22 * 2 : ℝ) / Real.sqrt (n : ℝ) ≤ 8 := by
          rw [div_le_iff₀ hq_pos]; linarith
        have hs2_le : ((sdel + 2 : ℕ) : ℝ) ≤ 2 * ((sdel + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hε_le : (17 / 16 : ℝ) * εm ≤ (17 / 16 : ℝ) * (2 ^ 22 * (2 * ((sdel + 1 : ℕ) : ℝ)) / (n : ℝ)) := by
          dsimp [εm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
          exact mul_le_mul_of_nonneg_left hs2_le (by positivity)
        calc |∑ x, Xsub (a.succAbove x) b * (m x - m0)|
            ≤ ∑ x, |Xsub (a.succAbove x) b * (m x - m0)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x, |Xsub (a.succAbove x) b| * |m x - m0| := Finset.sum_congr rfl (fun x _ => abs_mul _ _)
          _ ≤ ∑ x, |Xsub (a.succAbove x) b| * ((17 / 16 : ℝ) * εm) :=
              Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hm_diff x) (abs_nonneg _))
          _ = (∑ x, |Xsub (a.succAbove x) b|) * ((17 / 16 : ℝ) * εm) := (Finset.sum_mul _ _ _).symm
          _ ≤ (4096 * s / ((n : ℝ) * Real.sqrt (n : ℝ))) *
              ((17 / 16 : ℝ) * (2 ^ 22 * (2 * ((sdel + 1 : ℕ) : ℝ)) / (n : ℝ))) :=
              mul_le_mul hX1 hε_le (by positivity) (by positivity)
          _ = ((4096 * (17 / 16) * 2 ^ 22 * 2 : ℝ) / Real.sqrt (n : ℝ)) *
              (((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) := by
              field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]
          _ ≤ 8 * (((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 8 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by ring
      have htri := abs_add_le (m0 * ∑ x, Xsub (a.succAbove x) b) (∑ x, Xsub (a.succAbove x) b * (m x - m0))
      have h144 : 136 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 + 8 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 =
          144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by ring
      linarith
    have hF2 : |(∑ x, Xsub (a.succAbove x) b₂ * m x) / Z₂| ≤
        (8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) := by
      rw [abs_div, abs_of_pos hZ₂_pos, div_le_iff₀ hZ₂_pos]
      have h1 := hforce_col b₂
      have h2 := mul_le_mul_of_nonneg_left hZ₂_ge
        (show (0 : ℝ) ≤ (8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) by positivity)
      linarith
    have hF1 : |(∑ x, Xsub (a.succAbove x) b₁ * m x) / Z₁| ≤
        (8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) := by
      rw [abs_div, abs_of_pos hZ₁_pos, div_le_iff₀ hZ₁_pos]
      have h1 := hforce_col b₁
      have h2 := mul_le_mul_of_nonneg_left hZ₁_ge
        (show (0 : ℝ) ≤ (8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) by positivity)
      linarith
    -- Combine transport + forcing
    rw [hdiff]
    have htri1 := abs_add_le (∑ x, (μ x - ν x) * ℓdot x)
      ((∑ x, Xsub (a.succAbove x) b₂ * m x) / Z₂ - (∑ x, Xsub (a.succAbove x) b₁ * m x) / Z₁)
    have htri2 := abs_sub ((∑ x, Xsub (a.succAbove x) b₂ * m x) / Z₂)
      ((∑ x, Xsub (a.succAbove x) b₁ * m x) / Z₁)
    have hnn_rhs : (0 : ℝ) ≤ ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by positivity
    have h512 : 2 * ((8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2)) ≤
        512 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
      have h1 : 2 * ((8 / 7 : ℝ) * (144 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2)) =
          (2304 / 7 : ℝ) * (((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) := by ring
      have h2 : 512 * ((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 =
          512 * (((sdel + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn_rhs
    linarith

/-- Closed-form induction for `|Ldot Q X a b₁ - Ldot Q X a b₂|` from `s_del = T'` down to `0`:
`≤ (63/64)^d * (2048 * s / √n) + 2^15 * (s_del + 64) * s / n^2`. -/
private lemma Ldot_contraction_induction {n : ℕ} (hn : N0_threshold ≤ n)
    {P X : Matrix (Fin n) (Fin n) ℝ} (hP : IsRegularDS P)
    (hX_symm : ∀ i j, X i j = X j i)
    (hX_col0 : ∀ j, ∑ i : Fin n, X i j = 0)
    {s : ℝ} (hs_pos : 0 < s)
    (hX_inf : ∀ i j, |X i j| ≤ 128 * s / (n : ℝ) ^ 2)
    (hX_col1 : ∀ j, ∑ i : Fin n, |X i j| ≤ 4096 * s / ((n : ℝ) * Real.sqrt (n : ℝ)))
    (hX_l1 : ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤ 256 * s / Real.sqrt (n : ℝ)) :
    ∀ (d k : ℕ), d ≤ depthT' n → k + 2 + (depthT' n - d) = n →
      ∀ (r c : Fin (k + 2) → Fin n), Function.Injective r → Function.Injective c →
        ∀ a b₁ b₂ : Fin (k + 2),
          |Ldot (submat P r c) (submat X r c) a b₁ - Ldot (submat P r c) (submat X r c) a b₂| ≤
            (63 / 64 : ℝ) ^ d * (2048 * s / Real.sqrt (n : ℝ)) +
            2 ^ 15 * (((depthT' n - d) + 64 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
  intro d
  have hT3 := depthT3_small hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by unfold N0_threshold at hn; positivity
  have hq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  induction d with
  | zero =>
    intro k _ hk r c hr hc a b₁ b₂
    have hR_crude : ∀ {j : ℕ} (hj : j + 1 ≤ n) (hjs : n - (j + 1) ≤ depthT' n + 1)
        (r' c' : Fin (j + 1) → Fin n) (hr' : Function.Injective r') (hc' : Function.Injective c'),
        |Rtilde (submat P r' c') (submat X r' c')| ≤ 512 * s / Real.sqrt (n : ℝ) := by
      intro j hj hjs r' c' hr' hc'
      have h62 := cofactor_contraction_bound hn hj hjs hP r' c' hr' hc'
      dsimp only at h62
      have hX_sub : ∑ u : Fin (j + 1), ∑ v : Fin (j + 1), |X (r' u) (c' v)| ≤
          256 * s / Real.sqrt (n : ℝ) := by
        have h1 : ∀ u : Fin (j + 1), ∑ v : Fin (j + 1), |X (r' u) (c' v)| ≤ ∑ col : Fin n, |X (r' u) col| := by
          intro u
          rw [← Finset.sum_image (f := fun col => |X (r' u) col|) (fun v₁ _ v₂ _ h => hc' h)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
        calc ∑ u, ∑ v, |X (r' u) (c' v)|
            ≤ ∑ u, ∑ col : Fin n, |X (r' u) col| := Finset.sum_le_sum (fun u _ => h1 u)
          _ = ∑ row ∈ Finset.univ.image r', ∑ col : Fin n, |X row col| :=
              (Finset.sum_image (f := fun row : Fin n => ∑ col : Fin n, |X row col|)
                (fun u₁ _ u₂ _ h => hr' h)).symm
          _ ≤ ∑ row : Fin n, ∑ col : Fin n, |X row col| :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          _ ≤ 256 * s / Real.sqrt (n : ℝ) := hX_l1
      unfold Rtilde
      calc |∑ u, ∑ v, submat X r' c' u v * normCofactor (submat P r' c') u v|
          ≤ ∑ u, |∑ v, submat X r' c' u v * normCofactor (submat P r' c') u v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u, ∑ v, |submat X r' c' u v * normCofactor (submat P r' c') u v| :=
            Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ u, ∑ v, |X (r' u) (c' v)| * 2 := by
            apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _
            have hM := h62.2.2 u v
            have hM_pos : 0 < normCofactor (submat P r' c') u v := by linarith [hM.1]
            rw [abs_mul, abs_of_pos hM_pos]
            exact mul_le_mul_of_nonneg_left (by linarith [hM.2]) (abs_nonneg _)
        _ = (∑ u, ∑ v, |X (r' u) (c' v)|) * 2 := by simp_rw [← Finset.sum_mul]
        _ ≤ (256 * s / Real.sqrt (n : ℝ)) * 2 := mul_le_mul_of_nonneg_right hX_sub (by norm_num)
        _ = 512 * s / Real.sqrt (n : ℝ) := by ring
    have hL_le : ∀ b : Fin (k + 2), |Ldot (submat P r c) (submat X r c) a b| ≤ 1024 * s / Real.sqrt (n : ℝ) := by
      intro b
      unfold Ldot
      have h1 := hR_crude (j := k) (by omega) (by omega) (r ∘ a.succAbove) (c ∘ b.succAbove)
        (hr.comp Fin.succAbove_right_injective) (hc.comp Fin.succAbove_right_injective)
      change |Rtilde (delRowCol (submat P r c) a b) (delRowCol (submat X r c) a b)| ≤ 512 * s / Real.sqrt (n : ℝ) at h1
      have h2 := hR_crude (j := k + 1) (by omega) (by omega) r c hr hc
      have htri := abs_sub (Rtilde (delRowCol (submat P r c) a b) (delRowCol (submat X r c) a b))
        (Rtilde (submat P r c) (submat X r c))
      have hsum : 512 * s / Real.sqrt (n : ℝ) + 512 * s / Real.sqrt (n : ℝ) = 1024 * s / Real.sqrt (n : ℝ) := by ring
      linarith
    have htri := abs_sub (Ldot (submat P r c) (submat X r c) a b₁) (Ldot (submat P r c) (submat X r c) a b₂)
    simp only [pow_zero, one_mul]
    have hnn : 0 ≤ 2 ^ 15 * (((depthT' n - 0) + 64 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by positivity
    have hsum : 1024 * s / Real.sqrt (n : ℝ) + 1024 * s / Real.sqrt (n : ℝ) = 2048 * s / Real.sqrt (n : ℝ) := by ring
    linarith [hL_le b₁, hL_le b₂]
  | succ d' ih =>
    intro k hd' hk r c hr hc a b₁ b₂
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by unfold N0_threshold at hn; unfold depthT3 at hT3; omega⟩
    have hs_eq : n - (k' + 3) = depthT' n - (d' + 1) := by omega
    have hs_succ : depthT' n - d' = (depthT' n - (d' + 1)) + 1 := by omega
    have hk'_eq : k' + 2 + (depthT' n - d') = n := by omega
    let ω : ℝ := (63 / 64 : ℝ) ^ d' * (2048 * s / Real.sqrt (n : ℝ)) +
      2 ^ 15 * (((depthT' n - d') + 64 : ℕ) : ℝ) * s / (n : ℝ) ^ 2
    have hnext := ih k' (by omega) hk'_eq
    have hstep := one_step_Ldot_contraction hn (by omega : k' + 3 ≤ n) (by omega) hP
      hX_symm hX_col0 hs_pos hX_inf hX_col1 (by positivity : 0 ≤ ω) hnext r c hr hc a b₁ b₂
    rw [hs_eq] at hstep
    have halg : (63 / 64 : ℝ) * ω + 512 * (((depthT' n - (d' + 1)) + 1 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 =
        (63 / 64 : ℝ) ^ (d' + 1) * (2048 * s / Real.sqrt (n : ℝ)) +
        2 ^ 15 * (((depthT' n - (d' + 1)) + 64 : ℕ) : ℝ) * s / (n : ℝ) ^ 2 := by
      dsimp [ω]; rw [hs_succ]; push_cast; rw [pow_succ]; ring
    linarith

set_option maxHeartbeats 600000 in
/-- Lemma 6.4 (second-order lower bound for the log-ratio of permanents along `P(t)`):
For `N0_threshold ≤ m + 1`, `1 ≤ Δ ≤ 16 n^2`, and Sinkhorn scalings `d0, d`:
`Real.log ((scaledMatrix (toeplitzMatrix π) d).permanent / (scaledMatrix (T0 m) d0).permanent) ≥`
`(∑ i, ∑ j, X i j * (normCofactor P₀ i j - 1)) - 2 ^ 30 * Δ / (n ^ 2 * √n)`.
The name `lemma_6_3` follows an earlier numbering of the paper. -/
theorem lemma_6_3 {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    (hΔ1 : 1 ≤ quadDisp π) (hΔ2 : quadDisp π ≤ 16 * ((m + 1 : ℕ) : ℤ) ^ 2)
    {d0 d : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let Δ : ℝ := (quadDisp π : ℝ)
    let q : ℝ := Real.sqrt n
    let P0 := scaledMatrix (T0 m) d0
    let X := matDiff d0 d π
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), X i j * (normCofactor P0 i j - 1)) -
      2 ^ 30 * Δ / (n ^ 2 * q) ≤
      Real.log ((scaledMatrix (toeplitzMatrix π) d).permanent / P0.permanent) := by
  intro n Δ q P0 X
  have hn_pos : 0 < n := by positivity
  have hΔ_pos : 0 < Δ := by
    have : (0 : ℤ) < quadDisp π := by omega
    dsimp [Δ]; exact_mod_cast this
  let s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hn_pos
  have hq2 : q ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  have hq_ge : (2 ^ 33 : ℝ) ≤ q := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hN : (2 ^ 66 : ℝ) ≤ n := by unfold N0_threshold at hm; dsimp [n]; exact_mod_cast hm
    linarith [show ((2 ^ 33 : ℝ)) ^ 2 = 2 ^ 66 by norm_num]
  have h52iv := lemma_5_2_iv hm π hΔ1 hΔ2 hd0 hd
  rcases h52iv with ⟨hX_inf, hX_col2, hX_frob, _⟩
  -- Symmetry and zero column/row sums of X
  have hX_symm : ∀ i j, X i j = X j i := fun i j => matDiff_symm d0 d π i j
  have hP0_row : ∀ i, ∑ j : Fin (m + 1), P0 i j = 1 := fun i => by
    dsimp [P0, scaledMatrix]; have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  have hPpi_row : ∀ i, ∑ j : Fin (m + 1), scaledMatrix (toeplitzMatrix π) d i j = 1 := fun i => by
    dsimp [scaledMatrix]; have h := hd.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  have hX_row0 : ∀ i, ∑ j : Fin (m + 1), X i j = 0 := fun i => by
    dsimp [X, matDiff]; rw [Finset.sum_sub_distrib, hPpi_row i, hP0_row i, sub_self]
  have hX_col0 : ∀ j, ∑ i : Fin (m + 1), X i j = 0 := fun j => by
    have : ∀ i, X i j = X j i := fun i => hX_symm i j
    simp_rw [this]; exact hX_row0 j
  -- Column ℓ¹ and global ℓ¹ bounds on X by Cauchy–Schwarz from Lemma 5.2(iv)
  have hX_col1_cs : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), |X i j| ≤ 4096 * s / (n * q) := by
    intro j
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin (m + 1) => (1 : ℝ)) (fun i => |X i j|)
    have hl : ∑ i : Fin (m + 1), (1 : ℝ) * |X i j| = ∑ i, |X i j| := by simp
    have hr1 : Real.sqrt (∑ _i : Fin (m + 1), (1 : ℝ) ^ 2) = q := by
      simp [Finset.card_univ, Fintype.card_fin, q, n]
    have hr2 : Real.sqrt (∑ i : Fin (m + 1), |X i j| ^ 2) ≤ 4096 * s / n ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have heq : ∑ i, |X i j| ^ 2 = ∑ i, (X i j) ^ 2 := Finset.sum_congr rfl (fun i _ => sq_abs _)
      rw [heq]; exact hX_col2 j
    calc ∑ i, |X i j| ≤ q * (4096 * s / n ^ 2) := by
          rw [hl, hr1] at hcs; exact le_trans hcs (mul_le_mul_of_nonneg_left hr2 (le_of_lt hq_pos))
      _ = 4096 * s / (n * q) := by
          rw [← hq2]; field_simp [ne_of_gt hq_pos]
  have hX_l1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |X i j| ≤ 256 * s / q := by
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))
      (fun _ => (1 : ℝ)) (fun p => |X p.1 p.2|)
    have hl : ∑ p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) * |X p.1 p.2| = ∑ i, ∑ j, |X i j| := by
      rw [Fintype.sum_prod_type]; simp
    have hr1 : Real.sqrt (∑ _p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) ^ 2) = n := by
      have : ∑ _p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) ^ 2 = n ^ 2 := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, n, sq]
      rw [this, Real.sqrt_sq (le_of_lt hn_pos)]
    have hr2 : Real.sqrt (∑ p : Fin (m + 1) × Fin (m + 1), |X p.1 p.2| ^ 2) ≤ 256 * s / (n * q) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [Fintype.sum_prod_type]
      have heq : ∑ i, ∑ j, |X i j| ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sq_abs _))
      rw [heq]; exact hX_frob
    calc ∑ i, ∑ j, |X i j| ≤ n * (256 * s / (n * q)) := by
          rw [hl, hr1] at hcs; exact le_trans hcs (mul_le_mul_of_nonneg_left hr2 (le_of_lt hn_pos))
      _ = 256 * s / q := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]
  -- Write m = k + 1 so Fin (m + 1) = Fin (k + 2) for Ldot and Taylor
  obtain ⟨k, hk_eq⟩ : ∃ k, m = k + 1 := ⟨m - 1, by unfold N0_threshold at hm; omega⟩
  subst hk_eq
  let f : ℝ → ℝ := fun t => Real.log (segMat d0 d π t).permanent
  let f' : ℝ → ℝ := fun t => Rtilde (segMat d0 d π t) X
  let f'' : ℝ → ℝ := fun t =>
    ∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
      X i j * normCofactor (segMat d0 d π t) i j * Ldot (segMat d0 d π t) X i j
  have hseg_lin : ∀ t : ℝ, segMat d0 d π t = Matrix.of fun i j => P0 i j + t * X i j := by
    intro t; ext i j; exact segMat_eq_add d0 d π t i j
  have hf_eq : f = fun t => Real.log (Matrix.of fun i j => P0 i j + t * X i j).permanent := by
    funext t; dsimp [f]; rw [hseg_lin t]
  have hf'_eq : f' = fun t => Rtilde (Matrix.of fun i j => P0 i j + t * X i j) X := by
    funext t; dsimp [f']; rw [hseg_lin t]
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have hreg := lemma_5_2_v hm π hΔ1 hΔ2 hd0 hd ht.1 ht.2
    rw [hf_eq, hf'_eq]
    exact hasDerivAt_log_permanent_linear P0 X
      (by rw [← hseg_lin t]; exact ne_of_gt (permanent_pos_of_pos hreg.1))
  have hf'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    have hreg := lemma_5_2_v hm π hΔ1 hΔ2 hd0 hd ht.1 ht.2
    rw [hf'_eq]
    have hderiv := hasDerivAt_Rtilde_linear P0 X
      (by rw [← hseg_lin t]; exact ne_of_gt (permanent_pos_of_pos hreg.1))
      (fun a b => by rw [← hseg_lin t]; exact ne_of_gt (permanent_pos_of_pos (fun u v => hreg.1 _ _)))
    simpa only [← hseg_lin t] using hderiv
  -- Uniform bound on |f''(t)| for t ∈ [0, 1]
  have hf''_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ 2 ^ 31 * Δ / (n ^ 2 * q) := by
    intro t ht
    have hreg := lemma_5_2_v hm π hΔ1 hΔ2 hd0 hd ht.1 ht.2
    let Pt := segMat d0 d π t
    have hind := Ldot_contraction_induction hm hreg hX_symm hX_col0 hs_pos hX_inf hX_col1_cs hX_l1
      (depthT' (k + 2)) k (le_refl _) (by rw [Nat.sub_self, add_zero]) id id Function.injective_id Function.injective_id
    have hsub0 : depthT' (k + 2) - depthT' (k + 2) = 0 := Nat.sub_self _
    have hdecay : (63 / 64 : ℝ) ^ depthT' (k + 2) * (2048 * s / q) ≤ s / n ^ 2 := by
      have h63_le : (63 / 64 : ℝ) ^ depthT' (k + 2) ≤ (127 / 128 : ℝ) ^ depthT' (k + 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h127 := pow_127_div_128_depthT' (n := k + 2) (by omega)
      have hn2 : (1 : ℝ) ≤ n ^ 2 * q := by
        have h1 : (1 : ℝ) ≤ n := by unfold N0_threshold at hm; dsimp [n]; exact_mod_cast (by omega : 1 ≤ k + 2)
        have h1sq : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ h1
        have hq1 : (1 : ℝ) ≤ q := by linarith
        exact one_le_mul_of_one_le_of_one_le h1sq hq1
      calc (63 / 64 : ℝ) ^ depthT' (k + 2) * (2048 * s / q)
          ≤ (1 / (2 ^ 56 * n ^ 4)) * (2048 * s / q) :=
            mul_le_mul_of_nonneg_right (le_trans h63_le h127) (by positivity)
        _ = (2048 / (2 ^ 56 * (n ^ 2 * q))) * (s / n ^ 2) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]
        _ ≤ 1 * (s / n ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = s / n ^ 2 := one_mul _
    have hosc0 : ∀ i j₁ j₂ : Fin (k + 2), |Ldot Pt X i j₁ - Ldot Pt X i j₂| ≤ (2 ^ 21 + 1) * s / n ^ 2 := by
      intro i j₁ j₂
      have h1 := hind i j₁ j₂
      rw [hsub0] at h1
      have hsub_eq : submat Pt id id = Pt := rfl
      have hX_eq : submat X id id = X := rfl
      rw [hsub_eq, hX_eq] at h1
      have h1' : |Ldot Pt X i j₁ - Ldot Pt X i j₂| ≤
          (63 / 64 : ℝ) ^ depthT' (k + 2) * (2048 * s / q) +
          2 ^ 15 * ((0 + 64 : ℕ) : ℝ) * s / n ^ 2 := h1
      have h2 : 2 ^ 15 * ((0 + 64 : ℕ) : ℝ) * s / n ^ 2 = 2 ^ 21 * s / n ^ 2 := by push_cast; ring
      have h3 : s / n ^ 2 + 2 ^ 21 * s / n ^ 2 = (2 ^ 21 + 1) * s / n ^ 2 := by ring
      linarith
    have hL_pt : ∀ i j : Fin (k + 2), |Ldot Pt X i j| ≤ 2 ^ 22 * s / n ^ 2 := by
      intro i j
      have hlap_dot := sum_mul_normCofactor_Ldot_row Pt X hreg.1 i
      have hlap1 : ∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b = 1 :=
        sum_mul_normCofactor_row (ne_of_gt (permanent_pos_of_pos hreg.1)) i
      have hM_sub : ∀ b : Fin (k + 2), |normCofactor Pt i b - 1| ≤ 2 ^ 22 / n :=
        fun b => normCofactor_sub_one_le hm hreg i b
      have havg_bound : |∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b * Ldot Pt X i b| ≤ 2 * s / n ^ 2 := by
        rw [hlap_dot, abs_neg]
        have hzero : ∑ b : Fin (k + 2), X i b * normCofactor Pt i b =
            ∑ b : Fin (k + 2), X i b * (normCofactor Pt i b - 1) := by
          have h1 : ∑ b, X i b * (normCofactor Pt i b - 1) = (∑ b, X i b * normCofactor Pt i b) - ∑ b, X i b := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
          rw [h1, hX_row0 i, sub_zero]
        rw [hzero]
        have hXrow1 : ∑ b : Fin (k + 2), |X i b| ≤ 4096 * s / (n * q) := by
          have : ∀ b, |X i b| = |X b i| := fun b => by rw [hX_symm]
          simp_rw [this]; exact hX_col1_cs i
        have hcoef : (4096 * 2 ^ 22 : ℝ) / q ≤ 2 := by rw [div_le_iff₀ hq_pos]; linarith
        calc |∑ b, X i b * (normCofactor Pt i b - 1)|
            ≤ ∑ b, |X i b * (normCofactor Pt i b - 1)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b, |X i b| * |normCofactor Pt i b - 1| := Finset.sum_congr rfl (fun b _ => abs_mul _ _)
          _ ≤ ∑ b, |X i b| * (2 ^ 22 / n) :=
              Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hM_sub b) (abs_nonneg _))
          _ = (∑ b, |X i b|) * (2 ^ 22 / n) := (Finset.sum_mul _ _ _).symm
          _ ≤ (4096 * s / (n * q)) * (2 ^ 22 / n) := mul_le_mul_of_nonneg_right hXrow1 (by positivity)
          _ = ((4096 * 2 ^ 22 : ℝ) / q) * (s / n ^ 2) := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]
          _ ≤ 2 * (s / n ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 2 * s / n ^ 2 := by ring
      have hdecomp : Ldot Pt X i j =
          (∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b * Ldot Pt X i b) +
          ∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b) := by
        have h1 : ∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b) =
            (∑ b, Pt i b * normCofactor Pt i b) * Ldot Pt X i j -
            ∑ b : Fin (k + 2), Pt i b * normCofactor Pt i b * Ldot Pt X i b := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
        rw [h1, hlap1, one_mul]; ring
      rw [hdecomp]
      have hdiff_sum : |∑ b, Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b)| ≤
          (2 ^ 21 + 1) * s / n ^ 2 := by
        calc |∑ b, Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b)|
            ≤ ∑ b, |Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, (Pt i b * normCofactor Pt i b) * ((2 ^ 21 + 1) * s / n ^ 2) := by
              apply Finset.sum_le_sum; intro b _
              have hw_pos : 0 < Pt i b * normCofactor Pt i b :=
                mul_pos (hreg.1 i b) (normCofactor_pos_of_pos hreg.1 i b)
              rw [abs_mul, abs_of_pos hw_pos]
              exact mul_le_mul_of_nonneg_left (hosc0 i j b) (le_of_lt hw_pos)
          _ = (∑ b, Pt i b * normCofactor Pt i b) * ((2 ^ 21 + 1) * s / n ^ 2) := (Finset.sum_mul _ _ _).symm
          _ = (2 ^ 21 + 1) * s / n ^ 2 := by rw [hlap1, one_mul]
      have htri := abs_add_le (∑ b, Pt i b * normCofactor Pt i b * Ldot Pt X i b)
        (∑ b, Pt i b * normCofactor Pt i b * (Ldot Pt X i j - Ldot Pt X i b))
      have hnn : 0 ≤ s / n ^ 2 := by positivity
      have hcomb : 2 * s / n ^ 2 + (2 ^ 21 + 1) * s / n ^ 2 ≤ 2 ^ 22 * s / n ^ 2 := by
        have h1 : 2 * s / n ^ 2 + (2 ^ 21 + 1) * s / n ^ 2 = (2 ^ 21 + 3) * (s / n ^ 2) := by ring
        have h2 : 2 ^ 22 * s / n ^ 2 = 2 ^ 22 * (s / n ^ 2) := by ring
        rw [h1, h2]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      linarith
    -- Bound |f'' t| ≤ (∑_{i,j} |X i j|) * (17/16) * (2^22 * s / n^2) ≤ 2^31 * Δ / (n^2 * q)
    have h62_0 := cofactor_contraction_bound (n := k + 2) (k := k + 1) hm (le_refl _) (by omega) hreg
      id id Function.injective_id Function.injective_id
    dsimp only at h62_0
    dsimp only [f'']
    calc |∑ i, ∑ j, X i j * normCofactor Pt i j * Ldot Pt X i j|
        ≤ ∑ i, |∑ j, X i j * normCofactor Pt i j * Ldot Pt X i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |X i j * normCofactor Pt i j * Ldot Pt X i j| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |X i j| * ((17 / 16 : ℝ) * (2 ^ 22 * s / n ^ 2)) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have hM := h62_0.2.2 i j
          have hMeq : normCofactor (submat Pt id id) i j = normCofactor Pt i j := rfl
          rw [hMeq] at hM
          have hM_pos : 0 < normCofactor Pt i j := by linarith [hM.1]
          rw [abs_mul, abs_mul, abs_of_pos hM_pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hM.2 (hL_pt i j) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = (∑ i, ∑ j, |X i j|) * ((17 / 16 : ℝ) * (2 ^ 22 * s / n ^ 2)) := by simp_rw [← Finset.sum_mul]
      _ ≤ (256 * s / q) * ((17 / 16 : ℝ) * (2 ^ 22 * s / n ^ 2)) :=
          mul_le_mul_of_nonneg_right hX_l1 (by positivity)
      _ = (272 * 2 ^ 22 : ℝ) * (s ^ 2 / (n ^ 2 * q)) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
      _ ≤ 2 ^ 31 * (Δ / (n ^ 2 * q)) := by
          rw [hs2]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ 31 * Δ / (n ^ 2 * q) := by ring
  -- Apply Taylor order 2 on [0, 1]
  obtain ⟨c, hc, htaylor⟩ := taylor_order2_unit hf_deriv hf'_deriv
  have hf''_c := hf''_bound c (Set.Ioo_subset_Icc_self hc)
  have hf0 : f 0 = Real.log P0.permanent := by
    dsimp [f]; congr 2; ext i j; simp [segMat, P0]
  have hf1 : f 1 = Real.log (scaledMatrix (toeplitzMatrix π) d).permanent := by
    dsimp [f]; congr 2; ext i j; simp [segMat, P0]
  have hf'0 : f' 0 = ∑ i, ∑ j, X i j * (normCofactor P0 i j - 1) := by
    have hP0_eq : segMat d0 d π 0 = P0 := by ext i j; simp [segMat, P0]
    dsimp [f', Rtilde]; rw [hP0_eq]
    have hsub : ∑ i, ∑ j, X i j * (normCofactor P0 i j - 1) =
        (∑ i, ∑ j, X i j * normCofactor P0 i j) - ∑ i, ∑ j, X i j := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hX0 : ∑ i : Fin (k + 2), ∑ j : Fin (k + 2), X i j = 0 :=
      Finset.sum_eq_zero (fun i _ => hX_row0 i)
    linarith
  have hP0_pos : 0 < P0.permanent :=
    permanent_pos_of_pos (fun i j => mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos 1 i j)) (hd0.1 j))
  have hPpi_pos : 0 < (scaledMatrix (toeplitzMatrix π) d).permanent :=
    permanent_pos_of_pos (fun i j => mul_pos (mul_pos (hd.1 i) (toeplitzMatrix_pos π i j)) (hd.1 j))
  rw [Real.log_div (ne_of_gt hPpi_pos) (ne_of_gt hP0_pos), ← hf1, ← hf0, ← hf'0]
  have hneg := neg_abs_le (f'' c)
  have hhalf : (1 / 2 : ℝ) * (2 ^ 31 * Δ / (n ^ 2 * q)) = 2 ^ 30 * Δ / (n ^ 2 * q) := by ring
  linarith

/-! ### 3. Lemma 7.1: Adjacent Cofactor Smoothness and Diagonal Gap Positivity -/

/-- Adjacent column entry smoothness of `P₀`: `|P₀ r j - P₀ r (j + 1)| ≤ 2048 / n^2`. -/
private lemma P0_adj_col_diff {m : ℕ} (hm : 1 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) (r j : Fin (m + 1)) (hj : j.1 + 1 < m + 1) :
    |scaledMatrix (T0 m) d0 r j - scaledMatrix (T0 m) d0 r ⟨j.1 + 1, hj⟩| ≤
      2048 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by positivity
  let j1 : Fin (m + 1) := ⟨j.1 + 1, hj⟩
  have hsplit : scaledMatrix (T0 m) d0 r j - scaledMatrix (T0 m) d0 r j1 =
      d0 r * ((d0 j - d0 j1) * T0 m r j + d0 j1 * (T0 m r j - T0 m r j1)) := by
    dsimp [scaledMatrix]; ring
  rw [hsplit, abs_mul, abs_of_pos (hd0.1 r)]
  have hT_diff : |T0 m r j - T0 m r j1| ≤ 1 := by
    have hsym1 : T0 m r j = T0 m j r := toeplitzMatrix_symm (1 : Equiv.Perm (Fin m)) r j
    have hsym2 : T0 m r j1 = T0 m j1 r := toeplitzMatrix_symm (1 : Equiv.Perm (Fin m)) r j1
    rw [hsym1, hsym2, T0_row_diff j hj r]
    split_ifs <;> norm_num
  have hT_le : T0 m r j ≤ n := by
    have h1 : T0 m r j ≤ (m : ℝ) := toeplitzMatrix_le_m hm 1 r j
    dsimp [n]; push_cast; linarith
  have hlip := d0_lipschitz hm hd0 j hj
  have hlip' : |d0 j - d0 j1| ≤ 128 / n ^ 2 := by rw [abs_sub_comm]; exact le_of_lt hlip
  have hdr := le_of_lt (d_lt_eight_div_n hm 1 hd0 r)
  have hdj1 := le_of_lt (d_lt_eight_div_n hm 1 hd0 j1)
  have hinner : |(d0 j - d0 j1) * T0 m r j + d0 j1 * (T0 m r j - T0 m r j1)| ≤ 136 / n := by
    calc |(d0 j - d0 j1) * T0 m r j + d0 j1 * (T0 m r j - T0 m r j1)|
        ≤ |(d0 j - d0 j1) * T0 m r j| + |d0 j1 * (T0 m r j - T0 m r j1)| := abs_add_le _ _
      _ = |d0 j - d0 j1| * T0 m r j + d0 j1 * |T0 m r j - T0 m r j1| := by
          rw [abs_mul, abs_mul, abs_of_pos (toeplitzMatrix_pos 1 r j), abs_of_pos (hd0.1 j1)]
      _ ≤ (128 / n ^ 2) * n + (8 / n) * 1 :=
          add_le_add (mul_le_mul hlip' hT_le (le_of_lt (toeplitzMatrix_pos 1 r j)) (by positivity))
            (mul_le_mul hdj1 hT_diff (abs_nonneg _) (by positivity))
      _ = 136 / n := by field_simp [ne_of_gt hn_pos]; ring
  calc d0 r * |(d0 j - d0 j1) * T0 m r j + d0 j1 * (T0 m r j - T0 m r j1)|
      ≤ (8 / n) * (136 / n) := mul_le_mul hdr hinner (abs_nonneg _) (by positivity)
    _ ≤ 2048 / n ^ 2 := by
        have : (8 / n) * (136 / n) = 1088 / n ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg n)

/-- Regularity `(H1)–(H3)` for `P₀ = scaledMatrix (T0 m) d0` when `N0_threshold ≤ m + 1`. -/
private lemma P0_isRegularDS {m : ℕ} (hm : N0_threshold ≤ m + 1)
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0) :
    IsRegularDS (scaledMatrix (T0 m) d0) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hm3 : 3 ≤ m := by unfold N0_threshold at hm; omega
  have hn_pos : 0 < n := by positivity
  let P0 := scaledMatrix (T0 m) d0
  have hP0_pos : ∀ a b, 0 < P0 a b := fun a b =>
    mul_pos (mul_pos (hd0.1 a) (toeplitzMatrix_pos 1 a b)) (hd0.1 b)
  have hP0_symm : ∀ a b, P0 a b = P0 b a := fun a b => by
    dsimp [P0, scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
  have hP0_row : ∀ a, ∑ b, P0 a b = 1 := fun a => by
    dsimp [P0, scaledMatrix]; have h := hd0.2 a; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
  have hP0_col : ∀ b, ∑ a, P0 a b = 1 := fun b => by
    have : ∀ a, P0 a b = P0 b a := fun a => hP0_symm a b
    simp_rw [this]; exact hP0_row b
  have hH1 : ∀ a b, P0 a b ≤ 64 / n := fun a b => le_of_lt (scaledMatrix_lt_64_div_n hm1 1 hd0 a b)
  have hH2 : ∀ a b, colTV P0 a b ≤ 251 / 256 := fun a b =>
    le_trans (dobrushin_P0_le hm3 hd0 a b) (by norm_num)
  have hH3 : ∀ a : Fin (m + 1),
      7 * (m + 1) ≤ 10 * (Finset.univ.filter (fun b : Fin (m + 1) => 1 / (64 * n) ≤ P0 a b)).card := by
    intro a
    let S_good := Finset.univ.filter (fun b : Fin (m + 1) => 1 / (64 * n) ≤ P0 a b)
    let S_near := Finset.univ.filter (fun b : Fin (m + 1) => 8 * natDist a.1 b.1 < m + 1)
    have hcov : Finset.univ ⊆ S_good ∪ S_near := by
      intro b _
      by_cases hnear : 8 * natDist a.1 b.1 < m + 1
      · refine Finset.mem_union_right _ ?_
        simp only [S_near, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnear
      · apply Finset.mem_union_left
        simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
        push Not at hnear
        have hne : a ≠ b := fun h => by subst h; simp [natDist] at hnear
        have hT0 : n / 8 ≤ T0 m a b := by
          rw [T0_apply, if_neg hne]
          have hR : n ≤ 8 * (natDist a.1 b.1 : ℝ) := by dsimp [n]; exact_mod_cast hnear
          linarith
        have hd_lb : ∀ x, 1 / (2 * n) ≤ d0 x := fun x => by
          have hx := d_ge_inv_two_m hm1 1 hd0 x
          have hle : 2 * (m : ℝ) ≤ 2 * n := by dsimp [n]; push_cast; linarith
          rw [one_div]; exact le_trans (inv_anti₀ (by positivity) hle) hx
        have h1 := mul_le_mul (hd_lb a) hT0 (by positivity) (le_of_lt (hd0.1 a))
        have h2 := mul_le_mul h1 (hd_lb b) (by positivity)
          (mul_nonneg (le_of_lt (hd0.1 a)) (le_trans (by positivity : (0 : ℝ) ≤ n / 8) hT0))
        calc 1 / (64 * n) ≤ (1 / (2 * n)) * (n / 8) * (1 / (2 * n)) := by
              field_simp [ne_of_gt hn_pos]; norm_num
          _ ≤ P0 a b := h2
    have hnear_card : S_near.card ≤ 2 * (m / 8) + 1 := by
      have hle : S_near.card ≤ (Finset.range (2 * (m / 8) + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun b : Fin (m + 1) => b.1 + m / 8 - a.1) ?_ ?_
        · intro b hb
          have hlt : 8 * natDist a.1 b.1 < m + 1 := (Finset.mem_filter.mp hb).2
          unfold natDist at hlt; simp only [Finset.coe_range, Set.mem_Iio]; omega
        · intro x hx y hy heq
          have hx' : 8 * natDist a.1 x.1 < m + 1 := (Finset.mem_filter.mp hx).2
          have hy' : 8 * natDist a.1 y.1 < m + 1 := (Finset.mem_filter.mp hy).2
          unfold natDist at hx' hy'; dsimp only at heq; exact Fin.ext (by omega)
      simpa using hle
    have htot : m + 1 ≤ S_good.card + S_near.card := by
      calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
        _ ≤ (S_good ∪ S_near).card := Finset.card_le_card hcov
        _ ≤ S_good.card + S_near.card := Finset.card_union_le _ _
    change 7 * (m + 1) ≤ 10 * S_good.card
    unfold N0_threshold at hm; omega
  exact ⟨hP0_pos, hP0_symm, hP0_row, hP0_col, hH1, hH2, hH3⟩

/-- Adjacent cofactor smoothness of `P₀`: `|M(P₀)_{i, j} - M(P₀)_{i, j + 1}| ≤ 2 ^ 37 / n^2`. -/
private lemma normCofactor_P0_adj_diff {m : ℕ} (hm : N0_threshold ≤ m + 1)
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (i j : Fin (m + 1)) (hj : j.1 + 1 < m + 1) :
    |normCofactor (scaledMatrix (T0 m) d0) i j -
     normCofactor (scaledMatrix (T0 m) d0) i ⟨j.1 + 1, hj⟩| ≤
      2 ^ 37 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hn_pos : 0 < n := by positivity
  have hn_ge : (2 ^ 66 : ℝ) ≤ n := by unfold N0_threshold at hm; dsimp [n]; exact_mod_cast hm
  let P0 := scaledMatrix (T0 m) d0
  have hP0_reg : IsRegularDS P0 := P0_isRegularDS hm hd0
  -- Write m = k + 1 so Fin (m + 1) = Fin (k + 2) for exact_switching_identity
  obtain ⟨k, hk_eq⟩ : ∃ k, m = k + 1 := ⟨m - 1, by unfold N0_threshold at hm; omega⟩
  subst hk_eq
  let j1 : Fin (k + 2) := ⟨j.1 + 1, hj⟩
  -- Prove both ratios M_{i, b₁} / M_{i, b₂} ≤ 1 + 2^36 / n^2 for {b₁, b₂} = {j, j1}
  have hratio_pair : ∀ (b₁ b₂ : Fin (k + 2)), b₂ ≠ b₁ →
      (∀ r : Fin (k + 2), |P0 r b₁ - P0 r b₂| ≤ 2048 / n ^ 2) →
      normCofactor P0 i b₁ / normCofactor P0 i b₂ ≤ 1 + 2 ^ 36 / n ^ 2 := by
    intro b₁ b₂ hne hdiff_col
    have hsw := exact_switching_identity P0 i b₂ b₁ hne
      (ne_of_gt (permanent_pos_of_pos hP0_reg.1))
      (ne_of_gt (permanent_pos_of_pos (fun x y => hP0_reg.1 _ _)))
    dsimp only at hsw
    let k' : Fin (k + 1) := succAboveInv b₂ b₁ hne.symm
    let mv : Fin (k + 1) → ℝ := fun r => normCofactor (delRowCol P0 i b₂) r k'
    have h62 := cofactor_contraction_bound (n := k + 2) (k := k) hm (by omega)
      (by unfold depthT'; omega) hP0_reg i.succAbove b₂.succAbove
      Fin.succAbove_right_injective Fin.succAbove_right_injective
    dsimp only at h62
    have hm_rat : ∀ r₁ r₂ : Fin (k + 1), mv r₁ / mv r₂ ≤ 1 + 2 ^ 23 / n := by
      intro r₁ r₂
      have h := h62.2.1 r₁ r₂ k'
      have hs1 : k + 2 - (k + 1) = 1 := by omega
      rw [hs1] at h
      have h23 : 2 ^ 22 * ((1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 2 ^ 23 / n := by
        dsimp [n]; push_cast; ring
      simpa only [mv, delRowCol, submat, h23] using h
    have hm_pos : ∀ r, 0 < mv r := fun r => normCofactor_pos_of_pos (fun x y => hP0_reg.1 _ _) r k'
    let S2 : ℝ := ∑ r : Fin (k + 1), P0 (i.succAbove r) b₂
    let S1 : ℝ := ∑ r : Fin (k + 1), P0 (i.succAbove r) b₁
    have hS2_eq : S2 = 1 - P0 i b₂ := by
      have h := hP0_reg.2.2.2.1 b₂; rw [Fin.sum_univ_succAbove _ i] at h; dsimp [S2]; linarith
    have hS1_eq : S1 = 1 - P0 i b₁ := by
      have h := hP0_reg.2.2.2.1 b₁; rw [Fin.sum_univ_succAbove _ i] at h; dsimp [S1]; linarith
    have hS2_ge : (1 / 2 : ℝ) ≤ S2 := by
      have h := hP0_reg.2.2.2.2.1 i b₂
      have h64 : 64 / n ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    have hS1_ge : (1 / 2 : ℝ) ≤ S1 := by
      have h := hP0_reg.2.2.2.2.1 i b₁
      have h64 : 64 / n ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    have hS_diff : |S2 - S1| ≤ 2048 / n ^ 2 := by
      rw [hS2_eq, hS1_eq, show (1 - P0 i b₂) - (1 - P0 i b₁) = P0 i b₁ - P0 i b₂ by ring]
      exact hdiff_col i
    have hS_ratio : S2 / S1 ≤ 1 + 4096 / n ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < S1)]
      have h1 : S2 - S1 ≤ 2048 / n ^ 2 := le_trans (le_abs_self _) hS_diff
      have h2 := mul_le_mul_of_nonneg_left hS1_ge (show (0 : ℝ) ≤ 4096 / n ^ 2 by positivity)
      have hhalf : 4096 / n ^ 2 * (1 / 2) = 2048 / n ^ 2 := by ring
      linarith
    let p : Fin (k + 1) → ℝ := fun r => P0 (i.succAbove r) b₂ / S2
    let q : Fin (k + 1) → ℝ := fun r => P0 (i.succAbove r) b₁ / S1
    have hp_nn : ∀ r, 0 ≤ p r := fun r => div_nonneg (le_of_lt (hP0_reg.1 _ _)) (by linarith)
    have hq_nn : ∀ r, 0 ≤ q r := fun r => div_nonneg (le_of_lt (hP0_reg.1 _ _)) (by linarith)
    have hp_sum : ∑ r, p r = 1 := by dsimp [p]; rw [← Finset.sum_div, div_self (by linarith)]
    have hq_sum : ∑ r, q r = 1 := by dsimp [q]; rw [← Finset.sum_div, div_self (by linarith)]
    have htv_pq : (1 / 2 : ℝ) * ∑ r : Fin (k + 1), |p r - q r| ≤ 4096 / n := by
      have hpt : ∀ r : Fin (k + 1), |p r - q r| ≤
          |P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁| / S2 +
          P0 (i.succAbove r) b₁ * (|S1 - S2| / (S1 * S2)) := by
        intro r
        have heq : p r - q r = (P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁) / S2 +
            P0 (i.succAbove r) b₁ * ((S1 - S2) / (S1 * S2)) := by
          dsimp [p, q]; field_simp [show S1 ≠ 0 by linarith, show S2 ≠ 0 by linarith]; ring
        rw [heq]
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos (by linarith : 0 < S2)]
        · rw [abs_mul, abs_of_pos (hP0_reg.1 _ _), abs_div,
            abs_of_pos (mul_pos (by linarith : 0 < S1) (by linarith : 0 < S2))]
      have hsum1 : ∑ r : Fin (k + 1), |P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁| ≤ 2048 / n := by
        calc ∑ r : Fin (k + 1), |P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁|
            ≤ ∑ _r : Fin (k + 1), (2048 / n ^ 2) := Finset.sum_le_sum (fun r _ => by
              rw [abs_sub_comm]; exact hdiff_col (i.succAbove r))
          _ = ((k + 1 : ℕ) : ℝ) * (2048 / n ^ 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ n * (2048 / n ^ 2) := mul_le_mul_of_nonneg_right (by dsimp [n]; push_cast; linarith) (by positivity)
          _ = 2048 / n := by field_simp [ne_of_gt hn_pos]
      have hS1S2 : |S1 - S2| / S2 ≤ 4096 / n ^ 2 := by
        rw [abs_sub_comm, div_le_iff₀ (by linarith : 0 < S2)]
        have h2 := mul_le_mul_of_nonneg_left hS2_ge (show (0 : ℝ) ≤ 4096 / n ^ 2 by positivity)
        have hhalf : 4096 / n ^ 2 * (1 / 2) = 2048 / n ^ 2 := by ring
        linarith
      have hsum_pq : ∑ r : Fin (k + 1), |p r - q r| ≤ (2048 / n) / (1 / 2) + 4096 / n ^ 2 := by
        calc ∑ r, |p r - q r|
            ≤ ∑ r, (|P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁| / S2 +
                P0 (i.succAbove r) b₁ * (|S1 - S2| / (S1 * S2))) := Finset.sum_le_sum (fun r _ => hpt r)
          _ = (∑ r, |P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁|) / S2 +
              S1 * (|S1 - S2| / (S1 * S2)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
          _ = (∑ r, |P0 (i.succAbove r) b₂ - P0 (i.succAbove r) b₁|) / S2 + |S1 - S2| / S2 := by
              congr 1; field_simp [show S1 ≠ 0 by linarith, show S2 ≠ 0 by linarith]
          _ ≤ (2048 / n) / (1 / 2) + 4096 / n ^ 2 :=
              add_le_add (div_le_div₀ (by positivity) hsum1 (by norm_num) hS2_ge) hS1S2
      have h4096 : 4096 / n ^ 2 ≤ 4096 / n := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ n) (le_of_lt hn_pos)
        linarith [show n * n = n ^ 2 by ring]
      have hdiv2 : (2048 / n) / (1 / 2) = 4096 / n := by ring
      linarith
    obtain ⟨r_min, _, hr_min⟩ := Finset.exists_min_image Finset.univ mv Finset.univ_nonempty
    have hbirk := birkhoff_projective_contraction p q mv hp_nn hq_nn hp_sum hq_sum
      (hm_pos r_min) (by linarith [show (0 : ℝ) ≤ 2 ^ 23 / n by positivity] : 1 ≤ 1 + 2 ^ 23 / n)
      (fun r => hr_min r (Finset.mem_univ _))
      (fun r => by have h := hm_rat r r_min; rwa [div_le_iff₀ (hm_pos r_min)] at h)
    have hinner : (∑ r, p r * mv r) / (∑ r, q r * mv r) ≤ 1 + 2 ^ 35 / n ^ 2 := by
      have h1 : ((1 / 2 : ℝ) * ∑ r, |p r - q r|) * ((1 + 2 ^ 23 / n) - 1) ≤ 2 ^ 35 / n ^ 2 := by
        rw [add_sub_cancel_left]
        calc ((1 / 2 : ℝ) * ∑ r, |p r - q r|) * (2 ^ 23 / n)
            ≤ (4096 / n) * (2 ^ 23 / n) := mul_le_mul_of_nonneg_right htv_pq (by positivity)
          _ = 2 ^ 35 / n ^ 2 := by ring
      linarith
    have hfac : normCofactor P0 i b₁ / normCofactor P0 i b₂ =
        (S2 / S1) * ((∑ r, p r * mv r) / (∑ r, q r * mv r)) := by
      rw [hsw]
      have h1 : ∑ r, P0 (i.succAbove r) b₂ * mv r = S2 * ∑ r, p r * mv r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; dsimp [p]; field_simp [show S2 ≠ 0 by linarith]
      have h2 : ∑ r, P0 (i.succAbove r) b₁ * mv r = S1 * ∑ r, q r * mv r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; dsimp [q]; field_simp [show S1 ≠ 0 by linarith]
      rw [h1, h2]
      have hqm : 0 < ∑ r, q r * mv r :=
        Finset.sum_pos (fun r _ => mul_pos (div_pos (hP0_reg.1 _ _) (by linarith)) (hm_pos r)) Finset.univ_nonempty
      field_simp [show S1 ≠ 0 by linarith, show S2 ≠ 0 by linarith, ne_of_gt hqm]
    have hqm_nn : 0 ≤ (∑ r, p r * mv r) / (∑ r, q r * mv r) :=
      div_nonneg (Finset.sum_nonneg (fun r _ => mul_nonneg (hp_nn r) (le_of_lt (hm_pos r))))
        (Finset.sum_nonneg (fun r _ => mul_nonneg (hq_nn r) (le_of_lt (hm_pos r))))
    have hprod := mul_le_mul hS_ratio hinner hqm_nn (by positivity)
    rw [← hfac] at hprod
    have htiny : (4096 / n ^ 2) * (2 ^ 35 / n ^ 2) ≤ 2 ^ 34 / n ^ 2 := by
      have : (4096 / n ^ 2) * (2 ^ 35 / n ^ 2) = (2 ^ 47 / n ^ 2) * (1 / n ^ 2) := by ring
      rw [this]
      have h47 : 2 ^ 47 / n ^ 2 ≤ 2 ^ 34 := by
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        have hn2_ge : (2 ^ 66 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hn_ge 2
        linarith [show (2 ^ 47 : ℝ) ≤ 2 ^ 34 * (2 ^ 66) ^ 2 by norm_num]
      calc (2 ^ 47 / n ^ 2) * (1 / n ^ 2) ≤ 2 ^ 34 * (1 / n ^ 2) := mul_le_mul_of_nonneg_right h47 (by positivity)
        _ = 2 ^ 34 / n ^ 2 := by ring
    have h1 : (1 + 4096 / n ^ 2) * (1 + 2 ^ 35 / n ^ 2) =
        1 + (4096 + 2 ^ 35) / n ^ 2 + (4096 / n ^ 2) * (2 ^ 35 / n ^ 2) := by ring
    rw [h1] at hprod
    have h2 : (4096 + 2 ^ 35) / n ^ 2 + 2 ^ 34 / n ^ 2 ≤ 2 ^ 36 / n ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg n)
    linarith
  have hjne : j ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hr1 := hratio_pair j j1 hjne.symm (fun r => P0_adj_col_diff hm1 hd0 r j hj)
  have hr2 := hratio_pair j1 j hjne (fun r => by rw [abs_sub_comm]; exact P0_adj_col_diff hm1 hd0 r j hj)
  have hMj := normCofactor_sub_one_le hm hP0_reg i j
  have hMj1 := normCofactor_sub_one_le hm hP0_reg i j1
  have hMj_le2 : normCofactor P0 i j ≤ 2 := by
    have : 2 ^ 22 / n ≤ 1 := by rw [div_le_one hn_pos]; linarith
    linarith [(abs_le.mp hMj).2]
  have hMj1_le2 : normCofactor P0 i j1 ≤ 2 := by
    have : 2 ^ 22 / n ≤ 1 := by rw [div_le_one hn_pos]; linarith
    linarith [(abs_le.mp hMj1).2]
  have hMj_pos : 0 < normCofactor P0 i j := normCofactor_pos_of_pos hP0_reg.1 i j
  have hMj1_pos : 0 < normCofactor P0 i j1 := normCofactor_pos_of_pos hP0_reg.1 i j1
  rw [div_le_iff₀ hMj1_pos] at hr1
  rw [div_le_iff₀ hMj_pos] at hr2
  have hm1_mul := mul_le_mul_of_nonneg_left hMj1_le2 (show (0 : ℝ) ≤ 2 ^ 36 / n ^ 2 by positivity)
  have hm2_mul := mul_le_mul_of_nonneg_left hMj_le2 (show (0 : ℝ) ≤ 2 ^ 36 / n ^ 2 by positivity)
  have h2_37 : 2 ^ 36 / n ^ 2 * 2 = 2 ^ 37 / n ^ 2 := by ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Permanent diagonal autocorrelation `R_perm d0 d := ∑_{i + d < n} d0 i * d0 (i + d) * M(P₀)_{i, i + d}`. -/
noncomputable def permAutocorr {m : ℕ} (d0 : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (m + 1),
    if h : i.1 + k < m + 1 then
      d0 i * d0 ⟨i.1 + k, h⟩ * normCofactor (scaledMatrix (T0 m) d0) i ⟨i.1 + k, h⟩
    else 0

/-- Lemma 7.1 (diagonal gap positivity):
For `N0_threshold ≤ m + 1`, symmetric Sinkhorn scaling `d0` of `T₀`, and `1 ≤ k`, `k + 1 ≤ m`:
`3 / (8 * n^2) ≤ 2 * (permAutocorr d0 k - permAutocorr d0 (k + 1))`.
The name `lemma_6_4` follows an earlier numbering of the paper. -/
theorem lemma_6_4 {m : ℕ} (hm : N0_threshold ≤ m + 1)
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hsym : ∀ i : Fin (m + 1), d0 i = d0 (Fin.rev i))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m + 1) :
    3 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * (permAutocorr d0 k - permAutocorr d0 (k + 1)) := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hn_pos : 0 < n := by positivity
  have hn_ge : (2 ^ 66 : ℝ) ≤ n := by unfold N0_threshold at hm; dsimp [n]; exact_mod_cast hm
  let P0 := scaledMatrix (T0 m) d0
  have hP0_reg : IsRegularDS P0 := P0_isRegularDS hm hd0
  -- 1. Unimodal autocorrelation gap for R_cap: R_cap(k) - R_cap(k+1) ≥ 1 / (4 * n^2)
  have hd_unim : ∀ i j : Fin (m + 1), i.1 ≤ j.1 → 2 * j.1 ≤ m → d0 i ≤ d0 j := by
    intro i j hij hmid
    have hstep : ∀ (a : ℕ) (ha : a < m + 1) (b : ℕ) (hb : b < m + 1),
        a ≤ b → 2 * b ≤ m → d0 ⟨a, ha⟩ ≤ d0 ⟨b, hb⟩ := by
      intro a ha b
      induction b with
      | zero =>
        intro hb hab _
        have hfin : (⟨a, ha⟩ : Fin (m + 1)) = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
      | succ b' ih =>
        intro hb hab hmid'
        by_cases heq : a = b' + 1
        · subst heq; exact le_rfl
        · have hle : a ≤ b' := by omega
          have h1 := ih (by omega) hle (by omega)
          have h2 := le_of_lt (d0_strict_unimodal hd0 hsym ⟨b', by omega⟩ hb (by dsimp; omega))
          exact le_trans h1 h2
    exact hstep i.1 i.2 j.1 j.2 hij hmid
  have hd_min : ∀ i : Fin (m + 1), 1 / (2 * n) ≤ d0 i := fun i => by
    have hx := d_ge_inv_two_m hm1 1 hd0 i
    have hle : 2 * (m : ℝ) ≤ 2 * n := by dsimp [n]; push_cast; linarith
    rw [one_div]; exact le_trans (inv_anti₀ (by positivity) hle) hx
  have hcap_gap := unimodal_autocorr_gap d0 (1 / (2 * n)) (by positivity) hd_min hsym
    (by simpa only [Nat.add_sub_cancel] using hd_unim) k hk2
  have hcap_gap' : 1 / (4 * n ^ 2) ≤
      (∑ i : Fin (m + 1), if h : i.1 + k < m + 1 then d0 i * d0 ⟨i.1 + k, h⟩ else 0) -
      (∑ i : Fin (m + 1), if h : i.1 + (k + 1) < m + 1 then d0 i * d0 ⟨i.1 + (k + 1), h⟩ else 0) := by
    have : (1 / (2 * n)) ^ 2 = 1 / (4 * n ^ 2) := by ring
    rwa [← this]
  -- 2. Compare permAutocorr gap to R_cap gap: difference ≤ 2^45 / n^3
  let Rcap : ℕ → ℝ := fun r =>
    ∑ i : Fin (m + 1), if h : i.1 + r < m + 1 then d0 i * d0 ⟨i.1 + r, h⟩ else 0
  have herr : |(permAutocorr d0 k - permAutocorr d0 (k + 1)) - (Rcap k - Rcap (k + 1))| ≤ 2 ^ 45 / n ^ 3 := by
    have hdiff_eq : (permAutocorr d0 k - permAutocorr d0 (k + 1)) - (Rcap k - Rcap (k + 1)) =
        ∑ i : Fin (m + 1),
          ((if h : i.1 + k < m + 1 then
              d0 i * d0 ⟨i.1 + k, h⟩ * (normCofactor P0 i ⟨i.1 + k, h⟩ - 1) else 0) -
           (if h : i.1 + (k + 1) < m + 1 then
              d0 i * d0 ⟨i.1 + (k + 1), h⟩ * (normCofactor P0 i ⟨i.1 + (k + 1), h⟩ - 1) else 0)) := by
      unfold permAutocorr Rcap
      have h1 : ∀ r : ℕ, (∑ i : Fin (m + 1), if h : i.1 + r < m + 1 then
            d0 i * d0 ⟨i.1 + r, h⟩ * normCofactor P0 i ⟨i.1 + r, h⟩ else 0) -
          (∑ i : Fin (m + 1), if h : i.1 + r < m + 1 then d0 i * d0 ⟨i.1 + r, h⟩ else 0) =
          ∑ i : Fin (m + 1), if h : i.1 + r < m + 1 then
            d0 i * d0 ⟨i.1 + r, h⟩ * (normCofactor P0 i ⟨i.1 + r, h⟩ - 1) else 0 := by
        intro r; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring
      rw [Finset.sum_sub_distrib, ← h1 k, ← h1 (k + 1)]; ring
    rw [hdiff_eq]
    have hpt : ∀ i : Fin (m + 1),
        |(if h : i.1 + k < m + 1 then
            d0 i * d0 ⟨i.1 + k, h⟩ * (normCofactor P0 i ⟨i.1 + k, h⟩ - 1) else 0) -
         (if h : i.1 + (k + 1) < m + 1 then
            d0 i * d0 ⟨i.1 + (k + 1), h⟩ * (normCofactor P0 i ⟨i.1 + (k + 1), h⟩ - 1) else 0)| ≤
        (if i.1 + k = m then 2 ^ 28 / n ^ 3 else 2 ^ 44 / n ^ 4) := by
      intro i
      by_cases h1 : i.1 + (k + 1) < m + 1
      · have h0 : i.1 + k < m + 1 := by omega
        have hne_end : i.1 + k ≠ m := by omega
        rw [dif_pos h0, dif_pos h1, if_neg hne_end]
        let j : Fin (m + 1) := ⟨i.1 + k, h0⟩
        let j1 : Fin (m + 1) := ⟨i.1 + (k + 1), h1⟩
        have hj1_eq : j1 = ⟨j.1 + 1, by dsimp [j]; omega⟩ := Fin.ext (by dsimp [j, j1]; omega)
        have halg : d0 i * d0 j * (normCofactor P0 i j - 1) -
            d0 i * d0 j1 * (normCofactor P0 i j1 - 1) =
            d0 i * (d0 j - d0 j1) * (normCofactor P0 i j - 1) +
            d0 i * d0 j1 * (normCofactor P0 i j - normCofactor P0 i j1) := by ring
        rw [halg]
        have hdi := le_of_lt (d_lt_eight_div_n hm1 1 hd0 i)
        have hdj1 := le_of_lt (d_lt_eight_div_n hm1 1 hd0 j1)
        have hlip : |d0 j - d0 j1| ≤ 128 / n ^ 2 := by
          rw [hj1_eq, abs_sub_comm]; exact le_of_lt (d0_lipschitz hm1 hd0 j (by dsimp [j]; omega))
        have hMsub := normCofactor_sub_one_le hm hP0_reg i j
        have hMadj : |normCofactor P0 i j - normCofactor P0 i j1| ≤ 2 ^ 37 / n ^ 2 := by
          rw [hj1_eq]; exact normCofactor_P0_adj_diff hm hd0 i j (by dsimp [j]; omega)
        have ht1 : |d0 i * (d0 j - d0 j1) * (normCofactor P0 i j - 1)| ≤ 2 ^ 32 / n ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (hd0.1 i)]
          calc d0 i * |d0 j - d0 j1| * |normCofactor P0 i j - 1|
              ≤ (8 / n) * (128 / n ^ 2) * (2 ^ 22 / n) :=
                mul_le_mul (mul_le_mul hdi hlip (abs_nonneg _) (by positivity)) hMsub (abs_nonneg _) (by positivity)
            _ = 2 ^ 32 / n ^ 4 := by ring
        have ht2 : |d0 i * d0 j1 * (normCofactor P0 i j - normCofactor P0 i j1)| ≤ 2 ^ 43 / n ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (hd0.1 i), abs_of_pos (hd0.1 j1)]
          calc d0 i * d0 j1 * |normCofactor P0 i j - normCofactor P0 i j1|
              ≤ (8 / n) * (8 / n) * (2 ^ 37 / n ^ 2) :=
                mul_le_mul (mul_le_mul hdi hdj1 (le_of_lt (hd0.1 j1)) (by positivity)) hMadj (abs_nonneg _) (by positivity)
            _ = 2 ^ 43 / n ^ 4 := by ring
        have hsum12 : 2 ^ 32 / n ^ 4 + 2 ^ 43 / n ^ 4 ≤ 2 ^ 44 / n ^ 4 := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact le_trans (abs_add_le _ _) (by linarith)
      · by_cases h0 : i.1 + k < m + 1
        · have hend : i.1 + k = m := by omega
          rw [dif_pos h0, dif_neg h1, if_pos hend, sub_zero]
          have hdi := le_of_lt (d_lt_eight_div_n hm1 1 hd0 i)
          have hdj := le_of_lt (d_lt_eight_div_n hm1 1 hd0 ⟨i.1 + k, h0⟩)
          have hMsub := normCofactor_sub_one_le hm hP0_reg i ⟨i.1 + k, h0⟩
          rw [abs_mul, abs_mul, abs_of_pos (hd0.1 i), abs_of_pos (hd0.1 _)]
          calc d0 i * d0 ⟨i.1 + k, h0⟩ * |normCofactor P0 i ⟨i.1 + k, h0⟩ - 1|
              ≤ (8 / n) * (8 / n) * (2 ^ 22 / n) :=
                mul_le_mul (mul_le_mul hdi hdj (le_of_lt (hd0.1 _)) (by positivity)) hMsub (abs_nonneg _) (by positivity)
            _ = 2 ^ 28 / n ^ 3 := by ring
        · rw [dif_neg h0, dif_neg h1, sub_self, abs_zero]
          split_ifs <;> positivity
    -- Bound ∑_i (if i + k = m then 2^28/n^3 else 2^44/n^4) ≤ 2^28/n^3 + n * (2^44/n^4) ≤ 2^45/n^3
    have hsum_le : ∑ i : Fin (m + 1), (if i.1 + k = m then 2 ^ 28 / n ^ 3 else 2 ^ 44 / n ^ 4) ≤
        2 ^ 45 / n ^ 3 := by
      let i_end : Fin (m + 1) := ⟨m - k, by omega⟩
      have hite : ∀ i : Fin (m + 1),
          (if i.1 + k = m then 2 ^ 28 / n ^ 3 else 2 ^ 44 / n ^ 4) ≤
          (if i = i_end then 2 ^ 28 / n ^ 3 else 0) + 2 ^ 44 / n ^ 4 := by
        intro i
        by_cases he : i.1 + k = m
        · have heq : i = i_end := Fin.ext (by dsimp [i_end]; omega)
          rw [if_pos he, if_pos heq]; linarith [show (0 : ℝ) ≤ 2 ^ 44 / n ^ 4 by positivity]
        · have hne : i ≠ i_end := fun h => he (by have := congrArg Fin.val h; dsimp [i_end] at this; omega)
          rw [if_neg he, if_neg hne, zero_add]
      calc ∑ i : Fin (m + 1), (if i.1 + k = m then 2 ^ 28 / n ^ 3 else 2 ^ 44 / n ^ 4)
          ≤ ∑ i : Fin (m + 1), ((if i = i_end then 2 ^ 28 / n ^ 3 else 0) + 2 ^ 44 / n ^ 4) :=
            Finset.sum_le_sum (fun i _ => hite i)
        _ = 2 ^ 28 / n ^ 3 + n * (2 ^ 44 / n ^ 4) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 ^ 28 + 2 ^ 44) / n ^ 3 := by field_simp [ne_of_gt hn_pos]
        _ ≤ 2 ^ 45 / n ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum (fun i _ => hpt i)) hsum_le)
  have htiny : 2 ^ 45 / n ^ 3 ≤ 1 / (16 * n ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 ^ 45 * 16 ≤ n := by linarith
    have h2 : (2 ^ 45 * 16) * n ^ 2 ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg n)
    linarith [show 2 ^ 45 * (16 * n ^ 2) = 2 ^ 45 * 16 * n ^ 2 by ring, show 1 * n ^ 3 = n * n ^ 2 by ring]
  have hlo := neg_abs_le ((permAutocorr d0 k - permAutocorr d0 (k + 1)) - (Rcap k - Rcap (k + 1)))
  have hcap_gap'' : 1 / (4 * n ^ 2) ≤ Rcap k - Rcap (k + 1) := hcap_gap'
  have h38 : 3 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) = 2 * (1 / (4 * n ^ 2) - 1 / (16 * n ^ 2)) := by
    dsimp [n]; ring
  linarith

/-! ### 4. OEIS A374140 for All `n ≥ 2^66` -/

/-- Exact identity `A.permanent = cap A * (scaledMatrix A d).permanent` for symmetric positive `A`
with Sinkhorn scaling `d`. -/
private lemma permanent_eq_cap_mul_scaled {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : ∀ i j, A i j = A j i) (hA_pos : ∀ i j, 0 < A i j)
    {d : Fin n → ℝ} (hd : IsSinkhornScaling A d) :
    A.permanent = cap A * (scaledMatrix A d).permanent := by
  rw [cap_eq_prod_inv_sq hA_symm hA_pos hd]
  have hscaled : (scaledMatrix A d).permanent = (∏ i : Fin n, d i ^ 2) * A.permanent := by
    unfold Matrix.permanent scaledMatrix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    have hprod : ∏ j : Fin n, d (σ j) * A (σ j) j * d j =
        (∏ j : Fin n, d (σ j)) * (∏ j : Fin n, d j) * ∏ j : Fin n, A (σ j) j := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib]; ring
    rw [hprod, Equiv.prod_comp σ d, ← Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro j _; ring
  rw [hscaled, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∏ i : Fin n, (d i ^ 2)⁻¹ * d i ^ 2 = 1 :=
    Finset.prod_eq_one (fun i _ => inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos (hd.1 i))))
  rw [h1, one_mul]

/-- Exact Abel summation lower bound on the main permanent drift:
`(3 / (8 * n^2)) * Δ ≤ ∑ i, ∑ j, pertE d0 π i j * normCofactor P₀ i j`. -/
private lemma main_perm_drift_ge {m : ℕ} (hm : N0_threshold ≤ m + 1) (π : Equiv.Perm (Fin m))
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0)
    (hsym : ∀ i : Fin (m + 1), d0 i = d0 (Fin.rev i)) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let P0 := scaledMatrix (T0 m) d0
    3 / (8 * n ^ 2) * (quadDisp π : ℝ) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j * normCofactor P0 i j := by
  intro n P0
  have hm1 : 1 ≤ m := by unfold N0_threshold at hm; omega
  have hP0_symm : ∀ i j, P0 i j = P0 j i := fun i j => by
    dsimp [P0, scaledMatrix, T0]; rw [toeplitzMatrix_symm]; ring
  have hM_symm : ∀ i j, normCofactor P0 i j = normCofactor P0 j i := fun i j => by
    have htr : P0ᵀ = P0 := by ext a b; exact hP0_symm b a
    have := normCofactor_transpose P0 j i
    rwa [htr] at this
  -- Step 1: ∑_{i,j} E_{i,j} * M_{i,j} = ∑_{r < m} ((π r) - r) * (2 * permAutocorr d0 (r + 1))
  let g : ℕ → ℝ := fun r => if h : r < m then ((π ⟨r, h⟩).1 : ℝ) - (r : ℝ) else 0
  let β : ℕ → ℝ := fun r => 2 * permAutocorr d0 r
  have hsum_eq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j * normCofactor P0 i j =
      ∑ r ∈ Finset.range m, g r * β (r + 1) := by
    have hsym_term : ∀ i j, pertE d0 π i j * normCofactor P0 i j = pertE d0 π j i * normCofactor P0 j i :=
      fun i j => by rw [pertE_symm, hM_symm]
    -- Split ∑_{i, j} into (i < j) + (j < i) (since i = j gives pertE = 0)
    have hdiag0 : ∀ i, pertE d0 π i i * normCofactor P0 i i = 0 := fun i => by
      dsimp [pertE, T0, toeplitzMatrix]; simp
    have hdouble : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j * normCofactor P0 i j =
        2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1),
          pertE d0 π i j * normCofactor P0 i j := by
      have hsplit_i : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), pertE d0 π i j * normCofactor P0 i j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1), pertE d0 π i j * normCofactor P0 i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1), pertE d0 π i j * normCofactor P0 i j) := by
        intro i
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1))
            (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [← Finset.sum_union hdisj]
        have hunion : (Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1)) ∪
            (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1)) = Finset.univ.erase i := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact ⟨fun heq => by subst heq; omega, trivial⟩
            · exact ⟨fun heq => by subst heq; omega, trivial⟩
          · rintro ⟨hne, _⟩; have : j.1 ≠ i.1 := fun heq => hne (Fin.ext heq); omega
        rw [hunion, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag0 i, zero_add]
      simp_rw [hsplit_i, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.1),
            pertE d0 π i j * normCofactor P0 i j =
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1),
            pertE d0 π i j * normCofactor P0 i j := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hsym_term]
      rw [hswap]; ring
    rw [hdouble]
    -- Reindex ∑_i ∑_{j > i} by r = j - i - 1 ∈ Finset.range m
    have hreidx : ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1),
          pertE d0 π i j * normCofactor P0 i j =
        ∑ r ∈ Finset.range m, g r * permAutocorr d0 (r + 1) := by
      have hinner : ∀ i : Fin (m + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.1 < j.1),
            pertE d0 π i j * normCofactor P0 i j =
          ∑ r ∈ Finset.range m,
            if h : i.1 + (r + 1) < m + 1 then
              g r * (d0 i * d0 ⟨i.1 + (r + 1), h⟩ * normCofactor P0 i ⟨i.1 + (r + 1), h⟩)
            else 0 := by
        intro i
        have hsub : ∑ r ∈ (Finset.range m).filter (fun r => i.1 + (r + 1) < m + 1),
              (if h : i.1 + (r + 1) < m + 1 then
                g r * (d0 i * d0 ⟨i.1 + (r + 1), h⟩ * normCofactor P0 i ⟨i.1 + (r + 1), h⟩)
              else 0) =
            ∑ r ∈ Finset.range m,
              if h : i.1 + (r + 1) < m + 1 then
                g r * (d0 i * d0 ⟨i.1 + (r + 1), h⟩ * normCofactor P0 i ⟨i.1 + (r + 1), h⟩)
              else 0 := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro r hr hnot
          simp only [Finset.mem_filter] at hnot
          rw [dif_neg (fun h => hnot ⟨hr, h⟩)]
        rw [← hsub]
        refine Finset.sum_bij (fun j _ => j.1 - i.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hj2 := j.2
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
          have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro r hr
          have hr' := Finset.mem_filter.mp hr
          refine ⟨⟨i.1 + (r + 1), hr'.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 < i.1 + (r + 1); omega⟩,
            by dsimp; omega⟩
        · intro j hj
          have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := fun h => by subst h; omega
          have hrm : j.1 - i.1 - 1 < m := by have := j.2; omega
          have hlt_add : i.1 + (j.1 - i.1 - 1 + 1) < m + 1 := by have := j.2; omega
          rw [dif_pos hlt_add]
          have hjeq : (⟨i.1 + (j.1 - i.1 - 1 + 1), hlt_add⟩ : Fin (m + 1)) = j :=
            Fin.ext (by dsimp; omega)
          have hdist : distIdx hne = ⟨j.1 - i.1 - 1, hrm⟩ := Fin.ext (by dsimp [distIdx, natDist]; omega)
          have hE : pertE d0 π i j = d0 i * d0 j * g (j.1 - i.1 - 1) := by
            dsimp [pertE, T0, toeplitzMatrix, g]
            rw [dif_neg hne, dif_neg hne, dif_pos hrm, hdist]
            simp only [Equiv.Perm.one_apply]; push_cast; ring
          rw [hjeq, hE]; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      unfold permAutocorr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    rw [hreidx, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; dsimp [β]; ring
  -- Step 2: Abel summation using prefixExcess π (r + 1) - prefixExcess π r = g r and prefixExcess π 0 = prefixExcess π m = 0
  let S : ℕ → ℝ := fun r => (prefixExcess π r : ℝ)
  have hS0 : S 0 = 0 := by dsimp [S]; simp [prefixExcess]
  have hSm : S m = 0 := by dsimp [S]; rw [prefixExcess_eq_zero_of_ge π (le_refl m)]; simp
  have hS_step : ∀ r < m, S (r + 1) - S r = g r := by
    intro r hr
    dsimp [S, g]
    rw [dif_pos hr]
    have hZ : prefixExcess π (r + 1) - prefixExcess π r = ((π ⟨r, hr⟩).1 : ℤ) - (r : ℤ) := by
      unfold prefixExcess
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hdiff : Finset.univ.filter (fun d : Fin m => d.1 < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun d : Fin m => d.1 < r)) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun d : Fin m => d.1 < r) := by simp
      rw [hdiff, Finset.sum_insert hnot]; ring
    exact_mod_cast hZ
  have habel : ∀ L : ℕ, L ≤ m →
      ∑ r ∈ Finset.range L, g r * β (r + 1) =
        S L * β L + ∑ r ∈ Finset.range (L - 1), S (r + 1) * (β (r + 1) - β (r + 2)) := by
    intro L
    induction L with
    | zero => intro _; simp [hS0]
    | succ L' ih =>
      intro hL
      rw [Finset.sum_range_succ, ih (by omega), ← hS_step L' (by omega)]
      cases L' with
      | zero => simp [hS0]
      | succ L'' =>
        have hsub1 : L'' + 1 + 1 - 1 = L'' + 1 := by omega
        have hsub2 : L'' + 1 - 1 = L'' := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ]; ring
  rw [hsum_eq, habel m (le_refl m), hSm, zero_mul, zero_add]
  have hsum_S : ∑ r ∈ Finset.range (m - 1), S (r + 1) = (quadDisp π : ℝ) := by
    have h1 : ∑ r ∈ Finset.range m, S (r + 1) = (quadDisp π : ℝ) := by
      have hQ := quadDisp_eq_sum_prefixExcess π
      dsimp [S]; exact_mod_cast hQ.symm
    have hrange : Finset.range m = Finset.range ((m - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ] at h1
    have hlast : S (m - 1 + 1) = 0 := by rw [show m - 1 + 1 = m by omega]; exact hSm
    linarith
  rw [← hsum_S, Finset.mul_sum]
  apply Finset.sum_le_sum; intro r hr
  have hrlt : r < m - 1 := Finset.mem_range.mp hr
  have hSnn : 0 ≤ S (r + 1) := by dsimp [S]; exact_mod_cast prefixExcess_nonneg π (r + 1)
  have hgap : 3 / (8 * n ^ 2) ≤ β (r + 1) - β (r + 2) := by
    dsimp [β]; rw [← mul_sub]
    exact lemma_6_4 hm hd0 hsym (r + 1) (by omega) (by omega)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hgap hSnn

set_option maxHeartbeats 600000 in
/-- OEIS A374140 for all sizes `n ≥ N0_threshold = 2 ^ 66` (Theorem 1.5 of the paper, in the
non-strict form of the conjecture): for every permutation `π : Equiv.Perm (Fin (n - 1))`,
`(T0Nat n).permanent ≤ (toeplitzMatrixNat π).permanent`. The proof shows the strict inequality
for `π ≠ 1` and weakens it with `le_of_lt`. -/
theorem oeis_a374140_large_n : ∀ n : ℕ, N0_threshold ≤ n → OEIS_A374140_At n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by unfold N0_threshold at hn; omega⟩
  rw [← oeis_a374140_at_succ_iff]
  intro π
  by_cases h1 : π = 1
  · subst h1; exact le_rfl
  · -- Non-identity permutation has quadDisp π ≥ 1
    have hΔ1 : 1 ≤ quadDisp π := by
      have h2 := two_mul_quadDisp_eq_sum_sq π
      have hne : ∃ d : Fin m, π d ≠ d := by
        by_contra hall; push Not at hall
        exact h1 (Equiv.ext hall)
      rcases hne with ⟨d0, hd0⟩
      have hpos_d0 : (0 : ℤ) < ((π d0).1 - (d0.1 : ℤ)) ^ 2 := by
        have : ((π d0).1 : ℤ) ≠ (d0.1 : ℤ) := fun h => hd0 (Fin.ext (by exact_mod_cast h))
        positivity
      have hsum_pos : (0 : ℤ) < ∑ d : Fin m, ((π d).1 - (d.1 : ℤ)) ^ 2 :=
        Finset.sum_pos' (fun d _ => sq_nonneg _) ⟨d0, Finset.mem_univ _, hpos_d0⟩
      omega
    -- Split into Regime 1 (Δ > 16 n^2) and Regime 2 (1 ≤ Δ ≤ 16 n^2)
    by_cases hreg1 : 16 * ((m + 1 : ℕ) : ℤ) ^ 2 < quadDisp π
    · exact le_of_lt (global_regime_elimination_unconditional (by unfold N0_threshold at hn; omega) π hreg1)
    · push Not at hreg1
      -- Regime 2: combine Lemma 5.2(vi), Lemma 6.4, laplace_orthogonality, and Lemma 7.1.
      obtain ⟨d0, hd0⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm (m := m) 1) (toeplitzMatrix_pos 1)
      obtain ⟨d, hd⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm π) (toeplitzMatrix_pos π)
      have hsym_d0 : ∀ i : Fin (m + 1), d0 i = d0 (Fin.rev i) :=
        fun i => sinkhorn_toeplitz_persymm (1 : Equiv.Perm (Fin m)) hd0 i
      let nR : ℝ := ((m + 1 : ℕ) : ℝ)
      let Δ : ℝ := (quadDisp π : ℝ)
      let a : ℝ := cbrtR Δ
      let b : ℝ := cbrtR nR
      let s : ℝ := Real.sqrt Δ
      let q : ℝ := Real.sqrt nR
      let P0 := scaledMatrix (T0 m) d0
      let Ppi := scaledMatrix (toeplitzMatrix π) d
      let X := matDiff d0 d π
      let E := pertE d0 π
      let v := logRatio d0 d
      have hm1 : 1 ≤ m := by unfold N0_threshold at hn; omega
      have hn_pos : 0 < nR := by positivity
      have hn_ge : (2 ^ 66 : ℝ) ≤ nR := by unfold N0_threshold at hn; dsimp [nR]; exact_mod_cast hn
      have hΔ_pos : 0 < Δ := by dsimp [Δ]; exact_mod_cast (by omega : (0 : ℤ) < quadDisp π)
      have hroots := regime2_root_bounds hn π hΔ1 hreg1
      rcases hroots with ⟨hb_ge, hq_ge, ha_le, ha2_le, hs_le, _⟩
      have ha3 : a ^ 3 = Δ := cbrtR_cube (le_of_lt hΔ_pos)
      have hb3 : b ^ 3 = nR := cbrtR_cube (le_of_lt hn_pos)
      have hs2 : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
      have hq2 : q ^ 2 = nR := Real.sq_sqrt (le_of_lt hn_pos)
      have hb_pos : 0 < b := cbrtR_pos hn_pos
      have hq_pos : 0 < q := Real.sqrt_pos.mpr hn_pos
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
      -- Lemma 5.2(i), (ii), (iii), (v), (vi) and Lemma 6.4
      have h52i := lemma_5_2_i hm1 π hd0
      have h52ii := lemma_5_2_ii hn π hΔ1 hreg1 hd0
      have h52iii := lemma_5_2_iii hn π hΔ1 hreg1 hd0 hd
      have h52v0 := lemma_5_2_v hn π hΔ1 hreg1 hd0 hd (le_refl 0) (by norm_num)
      have h52vi := lemma_5_2_vi hn π hΔ1 hreg1 hd0
      have h63 := lemma_6_3 hn π hΔ1 hreg1 hd0 hd
      have hP0_reg : IsRegularDS P0 := by
        have : segMat d0 d π 0 = P0 := by ext i j; simp [segMat, P0]
        rwa [this] at h52v0
      have hM_sub : ∀ i j, |normCofactor P0 i j - 1| ≤ 2 ^ 22 / nR :=
        fun i j => normCofactor_sub_one_le hn hP0_reg i j
      -- Exact decomposition of log(perm(T(π)) / perm(T₀)) = log(cap T(π) / cap T₀) + log(perm P(π) / perm P₀)
      have hT0_pos : 0 < (T0 m).permanent := permanent_pos_of_pos (toeplitzMatrix_pos 1)
      have hTpi_pos : 0 < (toeplitzMatrix π).permanent := permanent_pos_of_pos (toeplitzMatrix_pos π)
      have hP0_perm_pos : 0 < P0.permanent := permanent_pos_of_pos hP0_reg.1
      have hPpi_perm_pos : 0 < Ppi.permanent :=
        permanent_pos_of_pos (fun i j => mul_pos (mul_pos (hd.1 i) (toeplitzMatrix_pos π i j)) (hd.1 j))
      have hcap0_pos : 0 < cap (T0 m) := by
        rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0]
        exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd0.1 i)))
      have hcappi_pos : 0 < cap (toeplitzMatrix π) := by
        rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd]
        exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd.1 i)))
      have hlog_split : Real.log ((toeplitzMatrix π).permanent / (T0 m).permanent) =
          Real.log (cap (toeplitzMatrix π) / cap (T0 m)) + Real.log (Ppi.permanent / P0.permanent) := by
        have h1 := permanent_eq_cap_mul_scaled (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd
        have h0 := permanent_eq_cap_mul_scaled (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0
        rw [h1, h0, mul_div_mul_comm,
          Real.log_mul (ne_of_gt (div_pos hcappi_pos hcap0_pos)) (ne_of_gt (div_pos hPpi_perm_pos hP0_perm_pos))]
      -- Orthogonality transfer: ∑ X * (M - 1) = ∑ E * (M - 1) + Rem3 + Rem4
      let Pt := scaledMatrix (toeplitzMatrix π) d0
      let ρ : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => Real.exp (v i + v j) - 1 - (v i + v j)
      have hX_decomp : ∀ i j, X i j = E i j + (v i + v j) * P0 i j + (v i + v j) * E i j + ρ i j * Pt i j := by
        intro i j
        have hPt : Pt i j = P0 i j + E i j := by dsimp [Pt, P0, E, scaledMatrix, pertE]; ring
        have hPpi : Ppi i j = Real.exp (v i + v j) * Pt i j := by
          dsimp [Ppi, Pt, scaledMatrix, v, logRatio]
          rw [Real.exp_add, Real.exp_log (div_pos (hd.1 i) (hd0.1 i)),
            Real.exp_log (div_pos (hd.1 j) (hd0.1 j))]
          field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hd0.1 j)]
        change Ppi i j - P0 i j = _
        dsimp [ρ]; rw [hPpi, hPt]; ring
      have horth : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (v i + v j) * P0 i j * (normCofactor P0 i j - 1) = 0 :=
        laplace_orthogonality hP0_reg.2.2.1 hP0_reg.2.2.2.1 (ne_of_gt hP0_perm_pos) v v
      have htransfer : (∑ i, ∑ j, E i j) + (∑ i, ∑ j, X i j * (normCofactor P0 i j - 1)) =
          (∑ i, ∑ j, E i j * normCofactor P0 i j) +
          (∑ i, ∑ j, (v i + v j) * E i j * (normCofactor P0 i j - 1)) +
          (∑ i, ∑ j, ρ i j * Pt i j * (normCofactor P0 i j - 1)) := by
        have h1 : ∀ i j, X i j * (normCofactor P0 i j - 1) =
            E i j * (normCofactor P0 i j - 1) + (v i + v j) * P0 i j * (normCofactor P0 i j - 1) +
            (v i + v j) * E i j * (normCofactor P0 i j - 1) + ρ i j * Pt i j * (normCofactor P0 i j - 1) := by
          intro i j; rw [hX_decomp i j]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        rw [horth]
        have hEM : (∑ i, ∑ j, E i j) + (∑ i, ∑ j, E i j * (normCofactor P0 i j - 1)) =
            ∑ i, ∑ j, E i j * normCofactor P0 i j := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        linarith
      -- Bound |Rem3| ≤ (1 / 64) * Δ / n^2
      have hRem3 : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (v i + v j) * E i j * (normCofactor P0 i j - 1)| ≤
          (1 / 64 : ℝ) * (Δ / nR ^ 2) := by
        have hE_l1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |E i j| ≤ 128 * s / q := by
          have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))
            (fun _ => (1 : ℝ)) (fun p => |E p.1 p.2|)
          have hl : ∑ p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) * |E p.1 p.2| = ∑ i, ∑ j, |E i j| := by
            rw [Fintype.sum_prod_type]; simp
          have hr1 : Real.sqrt (∑ _p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) ^ 2) = nR := by
            have : ∑ _p : Fin (m + 1) × Fin (m + 1), (1 : ℝ) ^ 2 = nR ^ 2 := by
              simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nR, sq]
            rw [this, Real.sqrt_sq (le_of_lt hn_pos)]
          have hr2 : Real.sqrt (∑ p : Fin (m + 1) × Fin (m + 1), |E p.1 p.2| ^ 2) ≤ 128 * s / (nR * q) := by
            rw [Real.sqrt_le_left (by positivity), Fintype.sum_prod_type]
            have heq : ∑ i, ∑ j, |E i j| ^ 2 = ∑ i, ∑ j, (E i j) ^ 2 :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sq_abs _))
            rw [heq]; exact h52i.2.2.1
          calc ∑ i, ∑ j, |E i j| ≤ nR * (128 * s / (nR * q)) := by
                rw [hl, hr1] at hcs; exact le_trans hcs (mul_le_mul_of_nonneg_left hr2 (le_of_lt hn_pos))
            _ = 128 * s / q := by field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]
        have hv_sum : ∀ i j, |v i + v j| ≤ 2 ^ 19 * b * s / nR ^ 2 := by
          intro i j
          have h1 : |v i| ≤ 2 ^ 18 * b * s / nR ^ 2 :=
            calc |v i| ≤ 2 ^ 17 * a ^ 2 / nR ^ 2 := h52iii.1 i
              _ ≤ 2 ^ 17 * (2 * b * s) / nR ^ 2 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by positivity)) (sq_nonneg nR)
              _ = 2 ^ 18 * b * s / nR ^ 2 := by ring
          have h2 : |v j| ≤ 2 ^ 18 * b * s / nR ^ 2 :=
            calc |v j| ≤ 2 ^ 17 * a ^ 2 / nR ^ 2 := h52iii.1 j
              _ ≤ 2 ^ 17 * (2 * b * s) / nR ^ 2 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by positivity)) (sq_nonneg nR)
              _ = 2 ^ 18 * b * s / nR ^ 2 := by ring
          have hsum2 : 2 ^ 18 * b * s / nR ^ 2 + 2 ^ 18 * b * s / nR ^ 2 = 2 ^ 19 * b * s / nR ^ 2 := by ring
          have := abs_add_le (v i) (v j); linarith
        have hb_le_q : b ≤ q := by
          have hsq : b ^ 2 ≤ q ^ 2 := by
            rw [hq2, ← hb3]
            have : 1 ≤ b := by linarith
            calc b ^ 2 = b ^ 2 * 1 := (mul_one _).symm
              _ ≤ b ^ 2 * b := mul_le_mul_of_nonneg_left this (sq_nonneg b)
              _ = b ^ 3 := by ring
          exact le_of_sq_le_sq hsq (le_of_lt hq_pos)
        have hcoef : 2 ^ 48 * b / (nR * q) ≤ 1 / 64 := by
          have h1 : 2 ^ 48 * b / (nR * q) ≤ 2 ^ 48 / nR := by
            rw [div_le_div_iff₀ (mul_pos hn_pos hq_pos) hn_pos]
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le_q (le_of_lt hn_pos)) (by positivity : (0 : ℝ) ≤ 2 ^ 48)
            linarith
          have h2 : 2 ^ 48 / nR ≤ 1 / 64 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
          exact le_trans h1 h2
        calc |∑ i, ∑ j, (v i + v j) * E i j * (normCofactor P0 i j - 1)|
            ≤ ∑ i, ∑ j, |(v i + v j) * E i j * (normCofactor P0 i j - 1)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ i, ∑ j, ((2 ^ 19 * b * s / nR ^ 2) * (2 ^ 22 / nR)) * |E i j| := by
              apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
              rw [abs_mul, abs_mul]
              have h1 := mul_le_mul (hv_sum i j) (hM_sub i j) (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (E i j))
              linarith
          _ = ((2 ^ 19 * b * s / nR ^ 2) * (2 ^ 22 / nR)) * (∑ i, ∑ j, |E i j|) := by
              simp_rw [← Finset.mul_sum]
          _ ≤ ((2 ^ 19 * b * s / nR ^ 2) * (2 ^ 22 / nR)) * (128 * s / q) :=
              mul_le_mul_of_nonneg_left hE_l1 (by positivity)
          _ = (2 ^ 48 * b / (nR * q)) * (Δ / nR ^ 2) := by
              rw [← hs2]; field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
          _ ≤ (1 / 64 : ℝ) * (Δ / nR ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      -- Bound |Rem4| ≤ (1 / 64) * Δ / n^2
      have hRem4 : |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ρ i j * Pt i j * (normCofactor P0 i j - 1)| ≤
          (1 / 64 : ℝ) * (Δ / nR ^ 2) := by
        have hPt_pos : ∀ i j, 0 < Pt i j := fun i j =>
          mul_pos (mul_pos (hd0.1 i) (toeplitzMatrix_pos π i j)) (hd0.1 j)
        have hPt_symm : ∀ i j, Pt i j = Pt j i := fun i j => by
          dsimp [Pt, scaledMatrix]; rw [toeplitzMatrix_symm]; ring
        have hPt_row : ∀ i, ∑ j : Fin (m + 1), Pt i j ≤ 2 := by
          intro i
          have heq : ∑ j : Fin (m + 1), Pt i j = 1 + rowPert d0 π i := by
            have h1 : ∀ j, Pt i j = P0 i j + E i j := fun j => by dsimp [Pt, P0, E, scaledMatrix, pertE]; ring
            simp_rw [h1, Finset.sum_add_distrib, hP0_reg.2.2.1 i]; rfl
          have h4608 : 4608 / b ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos hb_pos)]
            have : (2 ^ 22 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb_ge 2
            linarith [show (4608 : ℝ) ≤ (2 ^ 22 : ℝ) ^ 2 by norm_num]
          linarith [(abs_le.mp (h52ii.2.1 i)).2]
        have hρ_le : ∀ i j, |ρ i j| ≤ 2 * (v i ^ 2 + v j ^ 2) := by
          intro i j
          have hsum : |v i + v j| ≤ 1 / 2 := le_trans (abs_add_le _ _) (by linarith [h52iii.2.1 i, h52iii.2.1 j])
          have h1 := abs_exp_sub_one_sub_le_sq hsum
          have h2 : (v i + v j) ^ 2 ≤ 2 * (v i ^ 2 + v j ^ 2) := by
            have := sq_nonneg (v i - v j); linarith
          exact le_trans h1 h2
        have hv_l2_Δ : ∑ i : Fin (m + 1), v i ^ 2 ≤ 9 * (2 ^ 15) ^ 2 * Δ / (b ^ 2 * nR ^ 2) := by
          have ha5 : a ^ 5 / nR ^ 4 ≤ 9 * Δ / (b ^ 2 * nR ^ 2) := by
            have ha5_eq : a ^ 5 = a ^ 2 * Δ := by rw [← ha3]; ring
            have ha2_ub : a ^ 2 ≤ (3 * b ^ 2) ^ 2 := pow_le_pow_left₀ (cbrtR_nonneg (le_of_lt hΔ_pos)) ha_le 2
            rw [ha5_eq, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2_ub (le_of_lt hΔ_pos))
              (show 0 ≤ b ^ 2 * nR ^ 2 by positivity)
            have h2 : (3 * b ^ 2) ^ 2 * Δ * (b ^ 2 * nR ^ 2) = 9 * Δ * nR ^ 4 := by rw [← hb3]; ring
            linarith
          calc ∑ i, v i ^ 2 ≤ (2 ^ 15) ^ 2 * a ^ 5 / nR ^ 4 := h52iii.2.2
            _ = (2 ^ 15) ^ 2 * (a ^ 5 / nR ^ 4) := by ring
            _ ≤ (2 ^ 15) ^ 2 * (9 * Δ / (b ^ 2 * nR ^ 2)) := mul_le_mul_of_nonneg_left ha5 (by positivity)
            _ = 9 * (2 ^ 15) ^ 2 * Δ / (b ^ 2 * nR ^ 2) := by ring
        have hsum_vPt : ∑ i, ∑ j, (v i ^ 2 + v j ^ 2) * Pt i j ≤ 4 * ∑ i, v i ^ 2 := by
          have hsp : ∀ i j, (v i ^ 2 + v j ^ 2) * Pt i j = v i ^ 2 * Pt i j + v j ^ 2 * Pt i j :=
            fun i j => by ring
          simp_rw [hsp, Finset.sum_add_distrib]
          have hA : ∑ i, ∑ j, v i ^ 2 * Pt i j ≤ 2 * ∑ i, v i ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
            rw [← Finset.mul_sum, mul_comm 2]; exact mul_le_mul_of_nonneg_left (hPt_row i) (sq_nonneg _)
          have hB : ∑ i, ∑ j, v j ^ 2 * Pt i j ≤ 2 * ∑ j, v j ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
            have hcol : ∑ i, Pt i j = ∑ i, Pt j i := Finset.sum_congr rfl (fun i _ => hPt_symm i j)
            rw [← Finset.mul_sum, hcol, mul_comm 2]; exact mul_le_mul_of_nonneg_left (hPt_row j) (sq_nonneg _)
          linarith
        have hcoef : 9 * 2 ^ 55 / (b ^ 2 * nR) ≤ 1 / 64 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hb2 : (2 ^ 44 : ℝ) ≤ b ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hb_ge 2; linarith [show ((2 ^ 22 : ℝ)) ^ 2 = 2 ^ 44 by norm_num]
          have hbn : (2 ^ 44 : ℝ) * 2 ^ 66 ≤ b ^ 2 * nR := mul_le_mul hb2 hn_ge (by positivity) (by positivity)
          linarith [show (9 * 2 ^ 55 * 64 : ℝ) ≤ 2 ^ 44 * 2 ^ 66 by norm_num]
        calc |∑ i, ∑ j, ρ i j * Pt i j * (normCofactor P0 i j - 1)|
            ≤ ∑ i, ∑ j, |ρ i j * Pt i j * (normCofactor P0 i j - 1)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ i, ∑ j, (2 ^ 23 / nR) * ((v i ^ 2 + v j ^ 2) * Pt i j) := by
              apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
              rw [abs_mul, abs_mul, abs_of_pos (hPt_pos i j)]
              have h1 := mul_le_mul (hρ_le i j) (hM_sub i j) (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hPt_pos i j))
              have h23 : 2 * (v i ^ 2 + v j ^ 2) * (2 ^ 22 / nR) * Pt i j =
                  (2 ^ 23 / nR) * ((v i ^ 2 + v j ^ 2) * Pt i j) := by ring
              linarith
          _ = (2 ^ 23 / nR) * ∑ i, ∑ j, (v i ^ 2 + v j ^ 2) * Pt i j := by simp_rw [← Finset.mul_sum]
          _ ≤ (2 ^ 23 / nR) * (4 * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left hsum_vPt (by positivity)
          _ ≤ (2 ^ 23 / nR) * (4 * (9 * (2 ^ 15) ^ 2 * Δ / (b ^ 2 * nR ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_l2_Δ (by norm_num)) (by positivity)
          _ = (9 * 2 ^ 55 / (b ^ 2 * nR)) * (Δ / nR ^ 2) := by
              field_simp [ne_of_gt hn_pos, ne_of_gt hb_pos]; ring
          _ ≤ (1 / 64 : ℝ) * (Δ / nR ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      -- Bound Lemma 5.2(vi) error ≤ (1 / 64) * Δ / n^2 and Lemma 6.4 error ≤ (1 / 8) * Δ / n^2
      have herr52vi : 2 ^ 29 * Δ / (b ^ 2 * nR ^ 2) ≤ (1 / 64 : ℝ) * (Δ / nR ^ 2) := by
        have hb2 : (2 ^ 44 : ℝ) ≤ b ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hb_ge 2; linarith [show ((2 ^ 22 : ℝ)) ^ 2 = 2 ^ 44 by norm_num]
        have h1 : 2 ^ 29 / b ^ 2 ≤ 1 / 64 := by rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (by norm_num)]; linarith
        calc 2 ^ 29 * Δ / (b ^ 2 * nR ^ 2) = (2 ^ 29 / b ^ 2) * (Δ / nR ^ 2) := by ring
          _ ≤ (1 / 64 : ℝ) * (Δ / nR ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have herr63 : 2 ^ 30 * Δ / (nR ^ 2 * q) ≤ (1 / 8 : ℝ) * (Δ / nR ^ 2) := by
        have h1 : 2 ^ 30 / q ≤ 1 / 8 := by rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
        calc 2 ^ 30 * Δ / (nR ^ 2 * q) = (2 ^ 30 / q) * (Δ / nR ^ 2) := by ring
          _ ≤ (1 / 8 : ℝ) * (Δ / nR ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      -- Main drift ≥ (3 / 8) * Δ / n^2
      have hdrift := main_perm_drift_ge hn π hd0 hsym_d0
      -- Combine: log(perm T(π) / perm T₀) ≥ (3/8 - 1/64 - 1/8 - 1/64 - 1/64) * Δ / n^2 = (13/64) * Δ / n^2 > 0.
      have hlog_pos : 0 < Real.log ((toeplitzMatrix π).permanent / (T0 m).permanent) := by
        have h3 := neg_abs_le (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (v i + v j) * E i j * (normCofactor P0 i j - 1))
        have h4 := neg_abs_le (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ρ i j * Pt i j * (normCofactor P0 i j - 1))
        have hΔn2_pos : 0 < Δ / nR ^ 2 := by positivity
        dsimp only at h52vi h63 hdrift
        have h52vi' : (∑ i, ∑ j, E i j) - 2 ^ 29 * Δ / (b ^ 2 * nR ^ 2) ≤
            Real.log (cap (toeplitzMatrix π) / cap (T0 m)) := h52vi
        have h63' : (∑ i, ∑ j, X i j * (normCofactor P0 i j - 1)) - 2 ^ 30 * Δ / (nR ^ 2 * q) ≤
            Real.log (Ppi.permanent / P0.permanent) := h63
        have hdrift' : (3 / 8 : ℝ) * (Δ / nR ^ 2) ≤ ∑ i, ∑ j, E i j * normCofactor P0 i j := by
          have : 3 / (8 * nR ^ 2) * Δ = (3 / 8 : ℝ) * (Δ / nR ^ 2) := by ring
          linarith [show 3 / (8 * nR ^ 2) * Δ ≤ ∑ i, ∑ j, E i j * normCofactor P0 i j from hdrift]
        linarith
      have hratio_gt1 : 1 < (toeplitzMatrix π).permanent / (T0 m).permanent := by
        by_contra hle; push Not at hle
        have := Real.log_nonpos (le_of_lt (div_pos hTpi_pos hT0_pos)) hle
        linarith
      exact le_of_lt ((one_lt_div hT0_pos).mp hratio_gt1)

end ToeplitzPerm
