import ToeplitzPerm.SinkhornExistence
import ToeplitzPerm.VanDerWaerden
import ToeplitzPerm.GlobalElimination
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complete From-Scratch Proof of Theorem B: Wick–AM–GM, Trace Norm, and Unconditional Global Elimination

We prove all three parts of Theorem B completely from first principles (zero `sorry`, zero custom
axioms, zero external hypotheses):
1. **Theorem B(1) (`wick_amgm_bound`)**: for every real symmetric doubly stochastic matrix `P`
   with spectral decomposition `P = U diag(λ) Uᵀ` (`λ_{k₀} = 1`, `|λ_k| < 1` for `k ≠ k₀`),
   `P.permanent ≤ (n! / n^n) * ∏_{k ≠ k₀} (1 - |λ_k|)⁻¹`.
   Proved without measure-theoretic probability via the exact Marcus–Newman multi-index identity,
   finite root-of-unity averaging, elementary AM–GM, and 1D Gamma-integral induction!
2. **Theorem B(2) (`perm_P0_le_exp8`)**: for all `n = m + 1 ≥ 24`, the Sinkhorn scaling `P₀` of
   `T₀` satisfies `∑_{k ≠ k₀} |λ_k| ≤ 1 + 24 / n` and hence
   `P₀.permanent ≤ Real.exp 8 * (n! / n^n)`.
3. **Theorem B(3) (`global_regime_elimination_unconditional`)**: for EVERY `n = m + 1 ≥ 24` and
   EVERY `π : Equiv.Perm (Fin m)` with `16 * (m + 1)^2 < quadDisp π`,
   `(T0 m).permanent < (toeplitzMatrix π).permanent` — **100% unconditional!**
-/

open Finset BigOperators Matrix MeasureTheory Set

namespace ToeplitzPerm

/-! ### 1. Exact Marcus–Newman Identity & Sign-Flip Dominance `perm(P) ≤ perm(M)` -/

/-- Fiber-count vector of a function `f : Fin n → Fin n`: `cntVec f k = #{i | f i = k}`. -/
def cntVec {n : ℕ} (f : Fin n → Fin n) : Fin n → ℕ :=
  fun k => (Finset.univ.filter (fun i : Fin n => f i = k)).card

/-- Set of all achievable fiber-count vectors of functions `Fin n → Fin n`. -/
def allCntVecs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Fin n → Fin n)).image cntVec

lemma sum_cntVec {n : ℕ} (f : Fin n → Fin n) : ∑ k : Fin n, cntVec f k = n := by
  unfold cntVec
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma cntVec_le {n : ℕ} (f : Fin n → Fin n) (k : Fin n) : cntVec f k ≤ n :=
  calc cntVec f k ≤ ∑ j : Fin n, cntVec f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ = n := sum_cntVec f

lemma cntVec_comp_perm {n : ℕ} (f : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    cntVec (f ∘ σ) = cntVec f := by
  ext k; unfold cntVec
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro a _ b _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simp [hj], by simp⟩

/-- Exact cardinality of `{σ : Equiv.Perm (Fin n) | g ∘ σ = f}`:
equals `∏ k, (cntVec f k)!` if `cntVec f = cntVec g`, and `0` otherwise. -/
private lemma card_perm_comp_eq {n : ℕ} (f g : Fin n → Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = f)).card =
      if cntVec f = cntVec g then ∏ k : Fin n, (cntVec f k).factorial else 0 := by
  by_cases hcnt : cntVec f = cntVec g
  · simp only [hcnt, ↓reduceIte]
    -- Build bijection between {σ | g ∘ σ = f} and Π k : Fin n, ({i | f i = k} ≃ {j | g j = k})
    let F : Fin n → Finset (Fin n) := fun k => Finset.univ.filter (fun i => f i = k)
    let G : Fin n → Finset (Fin n) := fun k => Finset.univ.filter (fun j => g j = k)
    let S : Type := {σ : Equiv.Perm (Fin n) // g ∘ σ = f}
    let T : Type := ∀ k : Fin n, {i // i ∈ F k} ≃ {j // j ∈ G k}
    have hcard_S : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = f)).card =
        Fintype.card S := (Fintype.card_subtype _).symm
    -- Equivalence S ≃ T
    let eST : S ≃ T :=
      { toFun := fun ⟨σ, hσ⟩ k =>
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, by
              simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have h1 := congrFun hσ i
              simp only [Function.comp_apply] at h1
              rw [h1, hi]⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
              simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have h1 := congrFun hσ (σ.symm j)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              rw [← h1, hj]⟩
            left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
            right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
        invFun := fun τ =>
          ⟨{ toFun := fun i => (τ (f i) ⟨i, by simp [F]⟩).1
             invFun := fun j => ((τ (g j)).symm ⟨j, by simp [G]⟩).1
             left_inv := fun i => by
               have hgj : g (τ (f i) ⟨i, by simp [F]⟩).1 = f i := by
                 have hm := (τ (f i) ⟨i, by simp [F]⟩).2
                 simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                 exact hm
               have h2 : ∀ (k : Fin n) (hk : k = f i) (x : {j // j ∈ G k}),
                   x.1 = (τ (f i) ⟨i, by simp [F]⟩).1 → ((τ k).symm x).1 = i := by
                 rintro _ rfl x hx
                 have hx_eq : x = τ (f i) ⟨i, by simp [F]⟩ := Subtype.ext hx
                 rw [hx_eq, Equiv.symm_apply_apply]
               exact h2 _ hgj _ rfl
             right_inv := fun j => by
               have hfi : f ((τ (g j)).symm ⟨j, by simp [G]⟩).1 = g j := by
                 have hm := ((τ (g j)).symm ⟨j, by simp [G]⟩).2
                 simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm
                 exact hm
               have h2 : ∀ (k : Fin n) (hk : k = g j) (x : {i // i ∈ F k}),
                   x.1 = ((τ (g j)).symm ⟨j, by simp [G]⟩).1 → (τ k x).1 = j := by
                 rintro _ rfl x hx
                 have hx_eq : x = (τ (g j)).symm ⟨j, by simp [G]⟩ := Subtype.ext hx
                 rw [hx_eq, Equiv.apply_symm_apply]
               exact h2 _ hfi _ rfl },
           by
             funext i; dsimp
             have hm := (τ (f i) ⟨i, by simp [F]⟩).2
             simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hm
             exact hm⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext; ext i; rfl
        right_inv := fun τ => by
          funext k; ext ⟨i, hi⟩; dsimp
          have hfi : f i = k := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
          subst hfi; rfl }
    rw [hcard_S, Fintype.card_congr eST, Fintype.card_pi]
    apply Finset.prod_congr rfl; intro k _
    have hFk : Fintype.card {i // i ∈ F k} = cntVec f k := Fintype.card_coe (F k)
    have hGk : Fintype.card {j // j ∈ G k} = cntVec f k := by
      rw [Fintype.card_coe (G k)]; exact (congrFun hcnt k).symm
    have eFG : {i // i ∈ F k} ≃ {j // j ∈ G k} := Fintype.equivOfCardEq (hFk.trans hGk.symm)
    have heq_card : Fintype.card ({i // i ∈ F k} ≃ {j // j ∈ G k}) =
        Fintype.card (Equiv.Perm {i // i ∈ F k}) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eFG.symm)
    rw [heq_card, Fintype.card_perm, hFk, hcnt]
  · simp only [hcnt, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hcnt
    rw [← hσ, cntVec_comp_perm]

/-- Fiber-count weight sum `c_A(α) = ∑_{cntVec f = α} ∏_i A_{i, f i}`. -/
def fiberSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℕ) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α), ∏ i : Fin n, A i (f i)

/-- **Exact Marcus–Newman Identity**:
`(A * Bᵀ).permanent = ∑ α ∈ allCntVecs n, (∏ k, (α k)!) * fiberSum A α * fiberSum B α`. -/
theorem perm_mul_transpose_eq_sum_cnt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * Bᵀ).permanent =
      ∑ α ∈ allCntVecs n,
        (∏ k : Fin n, ((α k).factorial : ℝ)) * fiberSum A α * fiberSum B α := by
  unfold Matrix.permanent
  have hmul_entry : ∀ i j : Fin n, (A * Bᵀ) i j = ∑ k : Fin n, A i k * B j k := fun i j => by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hmul_entry, Fintype.prod_sum]
  rw [Finset.sum_comm]
  -- For each f, rewrite ∑ σ, ∏ i, (A (σ i) (f i) * B i (f i)) by grouping over g = f ∘ σ⁻¹
  have hrew_all : ∀ f : Fin n → Fin n,
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (A (σ i) (f i) * B i (f i))) =
      (∏ i : Fin n, B i (f i)) * (∏ k : Fin n, ((cntVec f k).factorial : ℝ)) *
        fiberSum A (cntVec f) := by
    intro f
    have hswap : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (A (σ i) (f i) * B i (f i))) =
        (∏ i : Fin n, (B i (f i) * A (σ i) (f i))) := fun σ =>
      Finset.prod_congr rfl (fun i _ => mul_comm _ _)
    simp_rw [hswap]
    -- Same proof with A and B swapped:
    have hsplit : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (B i (f i) * A (σ i) (f i))) =
        (∏ i : Fin n, B i (f i)) * (∏ j : Fin n, A j ((f ∘ σ.symm) j)) := by
      intro σ
      rw [Finset.prod_mul_distrib]
      congr 1
      have hcomp := Equiv.prod_comp σ (fun j => A j ((f ∘ σ.symm) j))
      simpa [Function.comp_apply] using hcomp
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => f ∘ σ.symm)
      (t := Finset.univ.filter (fun g : Fin n → Fin n => cntVec g = cntVec f))
      (fun σ _ => by simp [cntVec_comp_perm])]
    unfold fiberSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f ∘ σ.symm = g),
        (∏ j : Fin n, A j ((f ∘ σ.symm) j)) = ∏ j : Fin n, A j (g j) := by
      intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f ∘ σ.symm = g)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = f)).card := by
      refine Finset.card_bij (fun σ _ => σ) ?_ ?_ ?_
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i; have h1 := congrFun hσ (σ i); simpa [Function.comp_apply] using h1.symm
      · intro _ _ _ _ h; exact h
      · intro σ hσ; refine ⟨σ, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext j; have h1 := congrFun hσ (σ.symm j); simpa [Function.comp_apply] using h1.symm
    rw [hcard_eq, card_perm_comp_eq, if_pos hg.symm, Nat.cast_prod]
  simp_rw [hrew_all]
  rw [← Finset.sum_fiberwise_of_maps_to (g := cntVec) (t := allCntVecs n)
    (fun f _ => Finset.mem_image_of_mem _ (Finset.mem_univ f))]
  apply Finset.sum_congr rfl; intro α _
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α),
      (∏ i : Fin n, B i (f i)) * (∏ k : Fin n, ((cntVec f k).factorial : ℝ)) *
        fiberSum A (cntVec f) =
      ((∏ k : Fin n, ((α k).factorial : ℝ)) * fiberSum A α) * (∏ i : Fin n, B i (f i)) := by
    intro f hf; rw [(Finset.mem_filter.mp hf).2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold fiberSum; ring

/-- Multinomial fiber count identity: `#{f | cntVec f = α} * ∏ k, (α k)! = n!` for `α ∈ allCntVecs n`. -/
private lemma card_cntVec_fiber_mul_fact {n : ℕ} {α : Fin n → ℕ} (hα : α ∈ allCntVecs n) :
    ((Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α)).card : ℝ) *
      (∏ k : Fin n, ((α k).factorial : ℝ)) = (Nat.factorial n : ℝ) := by
  rcases Finset.mem_image.mp hα with ⟨f0, _, rfl⟩
  -- Count pairs (σ : Perm (Fin n)) by partitioning via f = f0 ∘ σ
  have hsum : (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = cntVec f0),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f0 ∘ σ = f)).card) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => f0 ∘ σ)
      (t := Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = cntVec f0))
      (fun σ _ => by simp [cntVec_comp_perm])]
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = cntVec f0),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => f0 ∘ σ = f)).card =
      ∏ k : Fin n, (cntVec f0 k).factorial := by
    intro f hf
    have hfeq : cntVec f = cntVec f0 := (Finset.mem_filter.mp hf).2
    rw [card_perm_comp_eq, if_pos hfeq, hfeq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hsum
  have hR : (((Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = cntVec f0)).card *
      ∏ k : Fin n, (cntVec f0 k).factorial : ℕ) : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast hsum
  simpa [Nat.cast_mul, Nat.cast_prod] using hR

/-- **Step A (Sign-Flip Dominance)**:
If `B i k = s k * A i k` with `s k ∈ {-1, 1}`, then `(A * Bᵀ).permanent ≤ (A * Aᵀ).permanent`! -/
theorem perm_le_perm_abs_sign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    (A * (Matrix.of fun i k => s k * A i k)ᵀ).permanent ≤ (A * Aᵀ).permanent := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => s k * A i k
  rw [perm_mul_transpose_eq_sum_cnt A B, perm_mul_transpose_eq_sum_cnt A A]
  apply Finset.sum_le_sum; intro α _
  have hB_eq : fiberSum B α = (∏ k : Fin n, s k ^ α k) * fiberSum A α := by
    unfold fiberSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f hf
    have hcnt : cntVec f = α := (Finset.mem_filter.mp hf).2
    have hprod_B : (∏ i : Fin n, B i (f i)) = (∏ i : Fin n, s (f i)) * (∏ i : Fin n, A i (f i)) := by
      rw [← Finset.prod_mul_distrib]; rfl
    rw [hprod_B]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.prod_congr rfl; intro k _
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = k), s (f i) = s k := by
      intro i hi; rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin n => f i = k)).card = α k := congrFun hcnt k
    rw [hcard]
  rw [hB_eq]
  have hs_le : ∏ k : Fin n, s k ^ α k ≤ 1 := by
    have habs : |∏ k : Fin n, s k ^ α k| = 1 := by
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one; intro k _
      rw [abs_pow]
      rcases hs k with h1 | h1 <;> simp [h1]
    exact le_trans (le_abs_self _) (le_of_eq habs)
  have hfac_nn : 0 ≤ (∏ k : Fin n, ((α k).factorial : ℝ)) * (fiberSum A α * fiberSum A α) :=
    mul_nonneg (Finset.prod_nonneg (fun k _ => Nat.cast_nonneg _)) (mul_self_nonneg _)
  calc (∏ k : Fin n, ((α k).factorial : ℝ)) * fiberSum A α * ((∏ k : Fin n, s k ^ α k) * fiberSum A α)
      = ((∏ k : Fin n, ((α k).factorial : ℝ)) * (fiberSum A α * fiberSum A α)) *
          (∏ k : Fin n, s k ^ α k) := by ring
    _ ≤ ((∏ k : Fin n, ((α k).factorial : ℝ)) * (fiberSum A α * fiberSum A α)) * 1 :=
        mul_le_mul_of_nonneg_left hs_le hfac_nn
    _ = (∏ k : Fin n, ((α k).factorial : ℝ)) * fiberSum A α * fiberSum A α := by ring

/-! ### 2. Finite Root-of-Unity Averaging & 1D Gamma-Integral Induction -/

/-- The `(n + 1)`-th roots of unity `ω n t = exp(2πi t / (n + 1))`. -/
private noncomputable def rootUnity (n : ℕ) (t : Fin (n + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) / ((n + 1 : ℕ) : ℂ))

private lemma norm_rootUnity (n : ℕ) (t : Fin (n + 1)) : ‖rootUnity n t‖ = 1 := by
  unfold rootUnity
  have harg : 2 * Real.pi * Complex.I * (t.1 : ℂ) / ((n + 1 : ℕ) : ℂ) =
      (((2 * Real.pi * (t.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_rootUnity (n : ℕ) (t : Fin (n + 1)) :
    starRingEnd ℂ (rootUnity n t) =
      Complex.exp (-(2 * Real.pi * Complex.I * (t.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) := by
  unfold rootUnity
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- Exact orthogonality of `(n + 1)`-th roots of unity for exponents `a, b ≤ n`. -/
private lemma rootUnity_orthog {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ t : Fin (n + 1), rootUnity n t ^ a * starRingEnd ℂ (rootUnity n t) ^ b) =
      if a = b then ((n + 1 : ℕ) : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / ((n + 1 : ℕ) : ℂ))
  have hterm : ∀ t : Fin (n + 1),
      rootUnity n t ^ a * starRingEnd ℂ (rootUnity n t) ^ b = ζ ^ t.1 := by
    intro t
    rw [conj_rootUnity]
    unfold rootUnity
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hab, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
          Complex.I_ne_zero
      have hn1_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hdiv : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ))
            = 2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / ((n + 1 : ℕ) : ℂ) := by
              push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hintC : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = ((k * ((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
        rw [div_eq_iff hn1_ne] at hdiv
        simpa [Int.cast_mul] using hdiv
      have hint : (a : ℤ) - (b : ℤ) = k * ((n + 1 : ℕ) : ℤ) := Int.cast_injective hintC
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : 1 ≤ |k| := Int.one_le_abs hkne
        have h2 : ((n + 1 : ℕ) : ℤ) ≤ |k * ((n + 1 : ℕ) : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n + 1 : ℕ))]
          nlinarith
        rw [← hint] at h2
        have h3 : |(a : ℤ) - (b : ℤ)| ≤ (n : ℤ) := by
          rw [abs_le]; constructor <;> omega
        omega
      rw [hk0, zero_mul] at hint
      exact hab (by omega)
    have hζ_pow : ζ ^ (n + 1) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hn1_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have harg : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / ((n + 1 : ℕ) : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn1_ne]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(a : ℤ) - (b : ℤ), rfl⟩
    have hsum_range : (∑ t : Fin (n + 1), ζ ^ t.1) = ∑ i ∈ Finset.range (n + 1), ζ ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) (n + 1)
    rw [hsum_range]
    have hgeom := geom_sum_mul ζ (n + 1)
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Elementary 1D exponential moment `∫_{r > 0} r^m * exp(-r) dr = m!` (from Mathlib's Gamma integral). -/
private lemma integral_pow_mul_exp_neg_Ioi (m : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ m * Real.exp (-r) = (m.factorial : ℝ) := by
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 := integral_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (q := (m : ℝ)) zero_lt_one hm_gt
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), r ^ m * Real.exp (-r)) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (m : ℝ) * Real.exp (-r ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    rw [Real.rpow_natCast, Real.rpow_one]
  rw [hcongr, h1]
  simp [Real.Gamma_nat_eq_factorial]

private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.exp (-r)) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (((m + 1 : ℕ) : ℝ) - 1)) (Set.Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  have hexp : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, mul_comm]

private lemma wick_integrableOn_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ s ∈ S, IntegrableOn (f s) (Set.Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun r => ∑ s ∈ S, f s r) (Set.Ioi (0 : ℝ)) volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioi 0) volume)
  | @insert a t ha ih =>
    have heq : (fun r => ∑ s ∈ insert a t, f s r) = fun r => f a r + ∑ s ∈ t, f s r := by
      ext r; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))

private lemma wick_setIntegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ s ∈ S, IntegrableOn (f s) (Set.Ioi (0 : ℝ)) volume) :
    (∫ r in Set.Ioi (0 : ℝ), ∑ s ∈ S, f s r) = ∑ s ∈ S, ∫ r in Set.Ioi (0 : ℝ), f s r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun r => ∑ s ∈ insert a t, f s r) = fun r => f a r + ∑ s ∈ t, f s r := by
      ext r; exact Finset.sum_insert ha
    have hint_t := wick_integrableOn_sum t f (fun s hs => hf s (Finset.mem_insert_of_mem hs))
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t)) hint_t, Finset.sum_insert ha,
      ih (fun s hs => hf s (Finset.mem_insert_of_mem hs))]

/-- Iterated 1D exponential integral `∫_{[0,∞)^k} F(r) ∏ e^{-r_i} dr` defined recursively on `k`. -/
private noncomputable def iterExpInt : ∀ (k : ℕ), ((Fin k → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | k + 1, F => ∫ r in Set.Ioi (0 : ℝ),
      iterExpInt k (fun x => F (Fin.snoc (α := fun _ => ℝ) x r)) * Real.exp (-r)

private lemma iterExpInt_sum_monomial {k : ℕ} {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (e : ι → Fin k → ℕ) :
    iterExpInt k (fun r => ∑ s ∈ S, c s * ∏ i : Fin k, (r i) ^ (e s i)) =
      ∑ s ∈ S, c s * ∏ i : Fin k, ((e s i).factorial : ℝ) := by
  induction k generalizing c with
  | zero => simp [iterExpInt]
  | succ k ih =>
    unfold iterExpInt
    have hinner : ∀ r : ℝ,
        iterExpInt k (fun x => ∑ s ∈ S, c s * ∏ i : Fin (k + 1),
          (Fin.snoc (α := fun _ => ℝ) x r i) ^ (e s i)) =
        ∑ s ∈ S, (c s * ∏ j : Fin k, ((e s (Fin.castSucc j)).factorial : ℝ)) *
          r ^ (e s (Fin.last k)) := by
      intro r
      have hfun : (fun x : Fin k → ℝ => ∑ s ∈ S, c s * ∏ i : Fin (k + 1),
            (Fin.snoc (α := fun _ => ℝ) x r i) ^ (e s i)) =
          fun x => ∑ s ∈ S, (c s * r ^ (e s (Fin.last k))) *
            ∏ j : Fin k, (x j) ^ (e s (Fin.castSucc j)) := by
        ext x; apply Finset.sum_congr rfl; intro s _
        rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
      rw [hfun, ih (fun s => c s * r ^ (e s (Fin.last k))) (fun s j => e s (Fin.castSucc j))]
      apply Finset.sum_congr rfl; intro s _; ring
    simp_rw [hinner, Finset.sum_mul]
    rw [wick_setIntegral_finset_sum]
    · apply Finset.sum_congr rfl; intro s _
      have hrew : (fun r : ℝ => ((c s * ∏ j : Fin k, ((e s (Fin.castSucc j)).factorial : ℝ)) *
            r ^ (e s (Fin.last k))) * Real.exp (-r)) =
          fun r => (c s * ∏ j : Fin k, ((e s (Fin.castSucc j)).factorial : ℝ)) *
            (r ^ (e s (Fin.last k)) * Real.exp (-r)) := by ext r; ring
      rw [hrew, integral_const_mul, integral_pow_mul_exp_neg_Ioi, Fin.prod_univ_castSucc]; ring
    · intro s _
      have hrew : (fun r : ℝ => ((c s * ∏ j : Fin k, ((e s (Fin.castSucc j)).factorial : ℝ)) *
            r ^ (e s (Fin.last k))) * Real.exp (-r)) =
          fun r => (c s * ∏ j : Fin k, ((e s (Fin.castSucc j)).factorial : ℝ)) *
            (r ^ (e s (Fin.last k)) * Real.exp (-r)) := by ext r; ring
      rw [hrew]
      exact (integrableOn_pow_mul_exp_neg_Ioi (e s (Fin.last k))).const_mul _

private lemma iterExpInt_nonneg_of_nonneg (k : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ r, (∀ i, 0 < r i) → 0 ≤ F r) : 0 ≤ iterExpInt k F := by
  induction k with
  | zero => exact hF Fin.elim0 (fun i => Fin.elim0 i)
  | succ k ih =>
    unfold iterExpInt
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    apply mul_nonneg _ (le_of_lt (Real.exp_pos _))
    apply ih
    intro x hx
    apply hF
    intro j; refine Fin.lastCases ?_ ?_ j
    · simpa using hr
    · intro i; simpa using hx i

private lemma iterExpInt_le_of_poly {k : ℕ} {ι₁ ι₂ : Type*}
    (S₁ : Finset ι₁) (c₁ : ι₁ → ℝ) (e₁ : ι₁ → Fin k → ℕ)
    (S₂ : Finset ι₂) (c₂ : ι₂ → ℝ) (e₂ : ι₂ → Fin k → ℕ)
    (hle : ∀ r : Fin k → ℝ, (∀ i, 0 < r i) →
      (∑ s ∈ S₁, c₁ s * ∏ i : Fin k, (r i) ^ (e₁ s i)) ≤
      (∑ s ∈ S₂, c₂ s * ∏ i : Fin k, (r i) ^ (e₂ s i))) :
    (∑ s ∈ S₁, c₁ s * ∏ i : Fin k, ((e₁ s i).factorial : ℝ)) ≤
    (∑ s ∈ S₂, c₂ s * ∏ i : Fin k, ((e₂ s i).factorial : ℝ)) := by
  -- Express difference as a single sum over S₁ ⊕ S₂ and apply iterExpInt_nonneg_of_nonneg
  let S : Finset (ι₁ ⊕ ι₂) := S₁.disjSum S₂
  let c : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun s => -c₁ s) c₂
  let e : ι₁ ⊕ ι₂ → Fin k → ℕ := Sum.elim e₁ e₂
  have hdiff : ∀ r : Fin k → ℝ,
      (∑ s ∈ S, c s * ∏ i : Fin k, (r i) ^ (e s i)) =
      (∑ s ∈ S₂, c₂ s * ∏ i : Fin k, (r i) ^ (e₂ s i)) -
      (∑ s ∈ S₁, c₁ s * ∏ i : Fin k, (r i) ^ (e₁ s i)) := by
    intro r
    dsimp [S, c, e]
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    ring
  have hnn : 0 ≤ iterExpInt k (fun r => ∑ s ∈ S, c s * ∏ i : Fin k, (r i) ^ (e s i)) := by
    apply iterExpInt_nonneg_of_nonneg
    intro r hr; rw [hdiff r]; linarith [hle r hr]
  rw [iterExpInt_sum_monomial] at hnn
  dsimp [S, c, e] at hnn
  rw [Finset.sum_disjSum] at hnn
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at hnn
  linarith

/-! ### 3. Theorem B(1): Wick–AM–GM Upper Bound -/

/-- **Theorem B(1) (Wick–AM–GM Spectral Permanent Upper Bound, 100% from scratch)**:
Let `P : Matrix (Fin n) (Fin n) ℝ` (`n ≥ 1`) be real symmetric with orthonormal eigenvector matrix
`U` (`∑ i, U i a * U i b = δ_{a,b}`) and eigenvalues `lam : Fin n → ℝ` such that `P = U diag(lam) Uᵀ`,
`|lam k0| = 1`, and `|lam k| < 1` for all `k ≠ k0`. Then
`P.permanent ≤ (n! / n^n) * ∏_{k ≠ k0} (1 - |lam k|)⁻¹`. -/
theorem wick_amgm_bound {n : ℕ} (hn : 1 ≤ n) (P U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (k0 : Fin n)
    (hU_orth : ∀ a b : Fin n, ∑ i : Fin n, U i a * U i b = if a = b then 1 else 0)
    (hP_spec : ∀ i j : Fin n, P i j = ∑ k : Fin n, lam k * U i k * U j k)
    (hlam0 : |lam k0| = 1) (hlam_lt : ∀ k : Fin n, k ≠ k0 → |lam k| < 1) :
    P.permanent ≤
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        ∏ k ∈ Finset.univ.erase k0, (1 - |lam k|)⁻¹ := by
  -- Step A: Factor P = A * Bᵀ with A_{i,k} = √|lam k| * U_{i,k}, B_{i,k} = sgn(lam k) * A_{i,k}
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => Real.sqrt |lam k| * U i k
  let s : Fin n → ℝ := fun k => if 0 ≤ lam k then 1 else -1
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => s k * A i k
  have hP_eq : P = A * Bᵀ := by
    ext i j
    rw [hP_spec i j, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    simp only [A, B, s, Matrix.transpose_apply, Matrix.of_apply]
    have hsq : Real.sqrt |lam k| * Real.sqrt |lam k| = |lam k| :=
      Real.mul_self_sqrt (abs_nonneg _)
    by_cases h0 : 0 ≤ lam k
    · simp only [h0, ↓reduceIte, one_mul]
      calc lam k * U i k * U j k = |lam k| * U i k * U j k := by rw [abs_of_nonneg h0]
        _ = (Real.sqrt |lam k| * Real.sqrt |lam k|) * U i k * U j k := by rw [hsq]
        _ = Real.sqrt |lam k| * U i k * (Real.sqrt |lam k| * U j k) := by ring
    · push Not at h0
      simp only [not_le.mpr h0, ↓reduceIte]
      calc lam k * U i k * U j k = -|lam k| * U i k * U j k := by rw [abs_of_neg h0]; ring
        _ = -(Real.sqrt |lam k| * Real.sqrt |lam k|) * U i k * U j k := by rw [hsq]
        _ = Real.sqrt |lam k| * U i k * (-1 * (Real.sqrt |lam k| * U j k)) := by ring
  have hstepA : P.permanent ≤ (A * Aᵀ).permanent := by
    rw [hP_eq]
    exact perm_le_perm_abs_sign A s (fun k => by dsimp [s]; split_ifs <;> simp)
  -- Step B: Pointwise root-of-unity average + AM-GM inequality on (0, ∞)^n
  have hpointwise : ∀ r : Fin n → ℝ, (∀ k, 0 < r k) →
      (∑ α ∈ allCntVecs n, (fiberSum A α ^ 2) * ∏ k : Fin n, (r k) ^ (α k)) ≤
      (∑ f : Fin n → Fin n, ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (cntVec f k)) *
        ∏ k : Fin n, (r k) ^ (cntVec f k)) := by
    intro r hr
    -- For each t : Fin n → Fin (n + 1), define z_k = √(r k) * ω(t k) and X_i = ∑_k A_{i,k} z_k
    let z : (Fin n → Fin (n + 1)) → Fin n → ℂ := fun t k =>
      ((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n (t k)
    let X : (Fin n → Fin (n + 1)) → Fin n → ℂ := fun t i =>
      ∑ k : Fin n, ((A i k : ℝ) : ℂ) * z t k
    -- Parseval: ∑_i ‖X t i‖^2 = ∑_k |lam k| * r k for every t
    have hnorm_sum : ∀ t : Fin n → Fin (n + 1),
        (∑ i : Fin n, ‖X t i‖ ^ 2) = ∑ k : Fin n, |lam k| * r k := by
      intro t
      have hC : ((∑ i : Fin n, ‖X t i‖ ^ 2 : ℝ) : ℂ) = ((∑ k : Fin n, |lam k| * r k : ℝ) : ℂ) := by
        have h1 : ∀ i : Fin n, ((‖X t i‖ ^ 2 : ℝ) : ℂ) = X t i * starRingEnd ℂ (X t i) := fun i => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [Complex.ofReal_sum, h1]
        have h2 : (∑ i : Fin n, X t i * starRingEnd ℂ (X t i)) =
            ∑ k : Fin n, ∑ l : Fin n,
              ((∑ i : Fin n, A i k * A i l : ℝ) : ℂ) * (z t k * starRingEnd ℂ (z t l)) := by
          have hexp : ∀ i : Fin n, X t i * starRingEnd ℂ (X t i) =
              ∑ k : Fin n, ∑ l : Fin n,
                ((A i k * A i l : ℝ) : ℂ) * (z t k * starRingEnd ℂ (z t l)) := by
            intro i; dsimp [X]
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l _
            simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
          simp_rw [hexp]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          rw [← Finset.sum_mul]
          congr 1; push_cast; rfl
        rw [h2]
        apply Finset.sum_congr rfl; intro k _
        have hA_orth : ∀ l : Fin n, ∑ i : Fin n, A i k * A i l = if k = l then |lam k| else 0 := by
          intro l
          have : (∑ i : Fin n, A i k * A i l) =
              (Real.sqrt |lam k| * Real.sqrt |lam l|) * (∑ i : Fin n, U i k * U i l) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [A]; ring
          rw [this, hU_orth k l]
          split_ifs with hkl
          · subst hkl; rw [mul_one, Real.mul_self_sqrt (abs_nonneg _)]
          · ring
        simp_rw [hA_orth]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          have hz_sq : z t k * starRingEnd ℂ (z t k) = ((r k : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            dsimp [z]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              norm_rootUnity, mul_one, Real.sq_sqrt (le_of_lt (hr k))]
          rw [hz_sq, Complex.ofReal_mul]
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      exact Complex.ofReal_injective hC
    -- AM-GM for each t: ∏_i ‖X t i‖^2 ≤ (1/n^n) * (∑_k |lam k| * r k)^n
    have hamgm_t : ∀ t : Fin n → Fin (n + 1),
        (∏ i : Fin n, ‖X t i‖ ^ 2) ≤ ((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n := by
      intro t
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) (fun i => ‖X t i‖ ^ 2)
        (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hn_pos])
        (fun i _ => sq_nonneg _)
      have hlhs : ∏ i : Fin n, (‖X t i‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
          (∏ i : Fin n, ‖X t i‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
        clear h1
        have hgen : ∀ s : Finset (Fin n),
            (∏ i ∈ s, (‖X t i‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ))) = (∏ i ∈ s, ‖X t i‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a b ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
              Real.mul_rpow (sq_nonneg _) (Finset.prod_nonneg (fun _ _ => sq_nonneg _))]
        exact hgen Finset.univ
      have hrhs : ∑ i : Fin n, (1 : ℝ) / (n : ℝ) * ‖X t i‖ ^ 2 =
          (1 / (n : ℝ)) * (∑ k : Fin n, |lam k| * r k) := by
        rw [← Finset.mul_sum, hnorm_sum t]
      rw [hlhs, hrhs] at h1
      have hprod_nn : 0 ≤ ∏ i : Fin n, ‖X t i‖ ^ 2 := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) h1 (le_of_lt hn_pos)
      rw [← Real.rpow_mul hprod_nn, one_div_mul_cancel (ne_of_gt hn_pos),
        Real.rpow_one, Real.rpow_natCast, mul_pow, _root_.one_div_pow] at hpow
      exact hpow
    -- Average over all t : Fin n → Fin (n + 1): compute the exact average of ∏_i ‖X t i‖^2
    have havg_lhs :
        (∑ t : Fin n → Fin (n + 1), ∏ i : Fin n, ‖X t i‖ ^ 2) =
        (((n + 1 : ℕ) : ℝ) ^ n) *
          ∑ α ∈ allCntVecs n, (fiberSum A α ^ 2) * ∏ k : Fin n, (r k) ^ (α k) := by
      apply Complex.ofReal_injective
      have hC_lhs : ((∑ t : Fin n → Fin (n + 1), ∏ i : Fin n, ‖X t i‖ ^ 2 : ℝ) : ℂ) =
          ∑ t : Fin n → Fin (n + 1), (∏ i : Fin n, X t i) * (∏ i : Fin n, starRingEnd ℂ (X t i)) := by
        push_cast
        apply Finset.sum_congr rfl; intro t _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hC_lhs]
      -- Expand ∏_i X t i = ∑_f (∏_i A i (f i)) * ∏_k z_k^{cntVec f k}
      have hprodX : ∀ t : Fin n → Fin (n + 1),
          (∏ i : Fin n, X t i) =
          ∑ α ∈ allCntVecs n, ((fiberSum A α : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (α k) := by
        intro t
        dsimp [X]
        rw [Fintype.prod_sum]
        have hterm : ∀ f : Fin n → Fin n,
            (∏ i : Fin n, ((A i (f i) : ℝ) : ℂ) * z t (f i)) =
            ((∏ i : Fin n, A i (f i) : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (cntVec f k) := by
          intro f
          rw [Finset.prod_mul_distrib]
          congr 1
          · push_cast; rfl
          · rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.prod_congr rfl; intro k _
            have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = k), z t (f i) = z t k := by
              intro i hi; rw [(Finset.mem_filter.mp hi).2]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const]; rfl
        simp_rw [hterm]
        rw [← Finset.sum_fiberwise_of_maps_to (g := cntVec) (t := allCntVecs n)
          (fun f _ => Finset.mem_image_of_mem _ (Finset.mem_univ f))]
        apply Finset.sum_congr rfl; intro α _
        have hrew : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α),
            ((∏ i : Fin n, A i (f i) : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (cntVec f k) =
            ((∏ i : Fin n, A i (f i) : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (α k) := by
          intro f hf; rw [(Finset.mem_filter.mp hf).2]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
        congr 1; unfold fiberSum; push_cast; rfl
      have hprodX_conj : ∀ t : Fin n → Fin (n + 1),
          (∏ i : Fin n, starRingEnd ℂ (X t i)) =
          ∑ β ∈ allCntVecs n, ((fiberSum A β : ℝ) : ℂ) * ∏ k : Fin n, starRingEnd ℂ (z t k) ^ (β k) := by
        intro t
        rw [← map_prod, hprodX t, map_sum]
        apply Finset.sum_congr rfl; intro β _
        rw [map_mul, Complex.conj_ofReal, map_prod]
        congr 1; apply Finset.prod_congr rfl; intro k _; rw [map_pow]
      simp_rw [hprodX, hprodX_conj]
      -- Swap ∑_t inside ∑_α ∑_β and apply rootUnity_orthog
      have hswap : (∑ t : Fin n → Fin (n + 1),
            (∑ α ∈ allCntVecs n, ((fiberSum A α : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (α k)) *
            (∑ β ∈ allCntVecs n, ((fiberSum A β : ℝ) : ℂ) * ∏ k : Fin n, starRingEnd ℂ (z t k) ^ (β k))) =
          ∑ α ∈ allCntVecs n, ∑ β ∈ allCntVecs n,
            ((fiberSum A α * fiberSum A β : ℝ) : ℂ) *
            ∑ t : Fin n → Fin (n + 1),
              ∏ k : Fin n, ((z t k) ^ (α k) * starRingEnd ℂ (z t k) ^ (β k)) := by
        have h1 : ∀ t : Fin n → Fin (n + 1),
            (∑ α ∈ allCntVecs n, ((fiberSum A α : ℝ) : ℂ) * ∏ k : Fin n, (z t k) ^ (α k)) *
            (∑ β ∈ allCntVecs n, ((fiberSum A β : ℝ) : ℂ) * ∏ k : Fin n, starRingEnd ℂ (z t k) ^ (β k)) =
            ∑ α ∈ allCntVecs n, ∑ β ∈ allCntVecs n,
              ((fiberSum A α * fiberSum A β : ℝ) : ℂ) *
              ∏ k : Fin n, ((z t k) ^ (α k) * starRingEnd ℂ (z t k) ^ (β k)) := by
          intro t
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro α _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _
          rw [Finset.prod_mul_distrib]; push_cast; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro α _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro β _
        rw [← Finset.mul_sum]
      rw [hswap]
      -- Evaluate inner sum over t : Fin n → Fin (n + 1) using Fintype.prod_sum + rootUnity_orthog
      have hinner_t : ∀ α ∈ allCntVecs n, ∀ β ∈ allCntVecs n,
          (∑ t : Fin n → Fin (n + 1),
            ∏ k : Fin n, ((z t k) ^ (α k) * starRingEnd ℂ (z t k) ^ (β k))) =
          if α = β then (((n + 1 : ℕ) : ℂ) ^ n) * ∏ k : Fin n, ((r k : ℝ) : ℂ) ^ (α k) else 0 := by
        intro α hα β hβ
        dsimp only [z]
        rw [← Fintype.prod_sum (fun (k : Fin n) (s : Fin (n + 1)) =>
          (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (α k) *
          starRingEnd ℂ (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (β k))]
        have hfactor : ∀ k : Fin n,
            (∑ s : Fin (n + 1), (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (α k) *
              starRingEnd ℂ (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (β k)) =
            if α k = β k then ((n + 1 : ℕ) : ℂ) * ((r k : ℝ) : ℂ) ^ (α k) else 0 := by
          intro k
          have hαle : α k ≤ n := by
            rcases Finset.mem_image.mp hα with ⟨f, _, rfl⟩; exact cntVec_le f k
          have hβle : β k ≤ n := by
            rcases Finset.mem_image.mp hβ with ⟨f, _, rfl⟩; exact cntVec_le f k
          have hpull : ∀ s : Fin (n + 1),
              (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (α k) *
                starRingEnd ℂ (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (β k) =
              (((Real.sqrt (r k) : ℝ) : ℂ) ^ (α k + β k)) *
                (rootUnity n s ^ (α k) * starRingEnd ℂ (rootUnity n s) ^ (β k)) := by
            intro s
            rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow, pow_add]; ring
          simp_rw [hpull, ← Finset.mul_sum, rootUnity_orthog hαle hβle]
          by_cases hab : α k = β k
          · simp only [hab, ↓reduceIte]
            have hsq : (((Real.sqrt (r k) : ℝ) : ℂ) ^ (β k + β k)) = ((r k : ℝ) : ℂ) ^ (β k) := by
              rw [← two_mul, pow_mul]
              congr 1; norm_cast; exact Real.sq_sqrt (le_of_lt (hr k))
            rw [hsq]; ring
          · simp [hab]
        have hprod_eq : (∏ k : Fin n, ∑ s : Fin (n + 1),
              (z (fun _ => s) k) ^ (α k) * starRingEnd ℂ (z (fun _ => s) k) ^ (β k)) =
            ∏ k : Fin n, if α k = β k then ((n + 1 : ℕ) : ℂ) * ((r k : ℝ) : ℂ) ^ (α k) else 0 :=
          Finset.prod_congr rfl (fun k _ => hfactor k)
        change (∏ k : Fin n, ∑ s : Fin (n + 1),
              (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (α k) *
              starRingEnd ℂ (((Real.sqrt (r k) : ℝ) : ℂ) * rootUnity n s) ^ (β k)) = _
        simp_rw [hfactor]
        by_cases hab : α = β
        · subst hab
          simp only [↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        · simp only [hab, ↓reduceIte]
          have hex : ∃ k : Fin n, α k ≠ β k := by
            by_contra hall; push Not at hall; exact hab (funext hall)
          rcases hex with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      have hsimp : (∑ α ∈ allCntVecs n, ∑ β ∈ allCntVecs n,
            ((fiberSum A α * fiberSum A β : ℝ) : ℂ) *
            ∑ t : Fin n → Fin (n + 1),
              ∏ k : Fin n, ((z t k) ^ (α k) * starRingEnd ℂ (z t k) ^ (β k))) =
          ∑ α ∈ allCntVecs n,
            ((fiberSum A α ^ 2 : ℝ) : ℂ) *
              ((((n + 1 : ℕ) : ℂ) ^ n) * ∏ k : Fin n, ((r k : ℝ) : ℂ) ^ (α k)) := by
        apply Finset.sum_congr rfl; intro α hα
        rw [Finset.sum_eq_single α]
        · rw [hinner_t α hα α hα]; simp [sq]
        · intro β hβ hne; rw [hinner_t α hα β hβ, if_neg (Ne.symm hne), mul_zero]
        · intro h; exact absurd hα h
      rw [hsimp]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _; ring
    -- Sum AM-GM over all t : Fin n → Fin (n + 1) and cancel (n + 1)^n > 0
    have hsum_le :
        (((n + 1 : ℕ) : ℝ) ^ n) *
          (∑ α ∈ allCntVecs n, (fiberSum A α ^ 2) * ∏ k : Fin n, (r k) ^ (α k)) ≤
        (((n + 1 : ℕ) : ℝ) ^ n) *
          (((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n) := by
      rw [← havg_lhs]
      have hconst_sum :
          (∑ _t : Fin n → Fin (n + 1), ((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n) =
          (((n + 1 : ℕ) : ℝ) ^ n) * (((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
      rw [← hconst_sum]
      exact Finset.sum_le_sum (fun t _ => hamgm_t t)
    have hpos_pow : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ n := by positivity
    have hle_pow : (∑ α ∈ allCntVecs n, (fiberSum A α ^ 2) * ∏ k : Fin n, (r k) ^ (α k)) ≤
        ((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n :=
      le_of_mul_le_mul_left hsum_le hpos_pow
    -- Expand (∑_k |lam k| * r k)^n = ∑_{f : Fin n → Fin n} ∏_k (|lam k| * r k)^(cntVec f k)
    have hrhs_exp : ((1 : ℝ) / (n : ℝ) ^ n) * (∑ k : Fin n, |lam k| * r k) ^ n =
        ∑ f : Fin n → Fin n, ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (cntVec f k)) *
          ∏ k : Fin n, (r k) ^ (cntVec f k) := by
      have hpow_eq : (∑ k : Fin n, |lam k| * r k) ^ n =
          ∏ _i : Fin n, ∑ k : Fin n, |lam k| * r k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow_eq, Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f _
      have hfiber : (∏ i : Fin n, |lam (f i)| * r (f i)) =
          (∏ k : Fin n, |lam k| ^ (cntVec f k)) * (∏ k : Fin n, (r k) ^ (cntVec f k)) := by
        rw [← Finset.prod_mul_distrib]
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl; intro k _
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = k),
            |lam (f i)| * r (f i) = |lam k| * r k := by
          intro i hi; rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, mul_pow]; rfl
      rw [hfiber]; ring
    rwa [← hrhs_exp]
  -- Step C: Integrate pointwise inequality with iterExpInt n!
  have hint_le := iterExpInt_le_of_poly
    (allCntVecs n) (fun α => fiberSum A α ^ 2) (fun α => α)
    (Finset.univ : Finset (Fin n → Fin n))
    (fun f => (1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (cntVec f k))
    cntVec hpointwise
  -- LHS equals (A * Aᵀ).permanent!
  have hlhs_eq : (∑ α ∈ allCntVecs n, (fiberSum A α ^ 2) * ∏ k : Fin n, ((α k).factorial : ℝ)) =
      (A * Aᵀ).permanent := by
    rw [perm_mul_transpose_eq_sum_cnt A A]
    apply Finset.sum_congr rfl; intro α _; ring
  -- RHS equals (n! / n^n) * ∑ α ∈ allCntVecs n, ∏ k, |lam k| ^ (α k)!
  have hrhs_eq : (∑ f : Fin n → Fin n,
        ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (cntVec f k)) *
        ∏ k : Fin n, ((cntVec f k).factorial : ℝ)) =
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        ∑ α ∈ allCntVecs n, ∏ k : Fin n, |lam k| ^ (α k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cntVec) (t := allCntVecs n)
      (fun f _ => Finset.mem_image_of_mem _ (Finset.mem_univ f)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α hα
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α),
        ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (cntVec f k)) *
          ∏ k : Fin n, ((cntVec f k).factorial : ℝ) =
        ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (α k)) *
          ∏ k : Fin n, ((α k).factorial : ℝ) := by
      intro f hf; rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hmult := card_cntVec_fiber_mul_fact hα
    calc ((Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α)).card : ℝ) *
          (((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (α k)) *
            ∏ k : Fin n, ((α k).factorial : ℝ))
        = (((Finset.univ.filter (fun f : Fin n → Fin n => cntVec f = α)).card : ℝ) *
            ∏ k : Fin n, ((α k).factorial : ℝ)) *
          ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (α k)) := by ring
      _ = (Nat.factorial n : ℝ) * ((1 : ℝ) / (n : ℝ) ^ n * ∏ k : Fin n, |lam k| ^ (α k)) := by
          rw [hmult]
      _ = ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * ∏ k : Fin n, |lam k| ^ (α k) := by ring
  -- Step D: Bound ∑ α ∈ allCntVecs n, ∏ k, |lam k|^{α k} ≤ ∏_{k ≠ k0} (1 - |lam k|)⁻¹
  have hgeom_le : (∑ α ∈ allCntVecs n, ∏ k : Fin n, |lam k| ^ (α k)) ≤
      ∏ k ∈ Finset.univ.erase k0, (1 - |lam k|)⁻¹ := by
    let fbox : Fin n → Fin (n + 1) → ℝ := fun k j =>
      if k = k0 then (if j.1 = 0 then 1 else 0) else |lam k| ^ j.1
    let proj : (Fin n → ℕ) → (Fin n → Fin (n + 1)) := fun α k =>
      if h : α k ≤ n ∧ k ≠ k0 then ⟨α k, Nat.lt_succ_of_le h.1⟩ else 0
    have hproj_inj : ∀ α ∈ allCntVecs n, ∀ β ∈ allCntVecs n, proj α = proj β → α = β := by
      intro α hα β hβ heq
      rcases Finset.mem_image.mp hα with ⟨f, _, rfl⟩
      rcases Finset.mem_image.mp hβ with ⟨g, _, rfl⟩
      have hne_eq : ∀ k : Fin n, k ≠ k0 → cntVec f k = cntVec g k := fun k hk => by
        have h1 := congrArg Fin.val (congrFun heq k)
        have hf_le : cntVec f k ≤ n := cntVec_le f k
        have hg_le : cntVec g k ≤ n := cntVec_le g k
        simpa [proj, hf_le, hg_le, hk] using h1
      ext k
      by_cases hk : k = k0
      · subst hk
        have hf := sum_cntVec f; have hg := sum_cntVec g
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hf hg
        have hrest : ∑ j ∈ Finset.univ.erase k, cntVec f j = ∑ j ∈ Finset.univ.erase k, cntVec g j :=
          Finset.sum_congr rfl (fun j hj => hne_eq j (Finset.ne_of_mem_erase hj))
        omega
      · exact hne_eq k hk
    have hprod_proj : ∀ α ∈ allCntVecs n,
        (∏ k : Fin n, |lam k| ^ (α k)) = ∏ k : Fin n, fbox k (proj α k) := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨f, _, rfl⟩
      apply Finset.prod_congr rfl; intro k _
      by_cases hk : k = k0
      · subst hk; simp [fbox, proj, hlam0]
      · have hle : cntVec f k ≤ n := cntVec_le f k
        simp [fbox, proj, hk, hle]
    have hsum_box :
        (∑ α ∈ allCntVecs n, ∏ k : Fin n, |lam k| ^ (α k)) ≤
        ∑ β : Fin n → Fin (n + 1), ∏ k : Fin n, fbox k (β k) := by
      calc (∑ α ∈ allCntVecs n, ∏ k : Fin n, |lam k| ^ (α k))
          = ∑ α ∈ allCntVecs n, ∏ k : Fin n, fbox k (proj α k) :=
            Finset.sum_congr rfl hprod_proj
        _ = ∑ β ∈ (allCntVecs n).image proj, ∏ k : Fin n, fbox k (β k) :=
            (Finset.sum_image (f := fun β : Fin n → Fin (n + 1) => ∏ k : Fin n, fbox k (β k))
              hproj_inj).symm
        _ ≤ ∑ β : Fin n → Fin (n + 1), ∏ k : Fin n, fbox k (β k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun β _ _ => Finset.prod_nonneg (fun k _ => by
                dsimp [fbox]; split_ifs <;> positivity))
    have hbox_prod :
        (∑ β : Fin n → Fin (n + 1), ∏ k : Fin n, fbox k (β k)) =
        ∏ k ∈ Finset.univ.erase k0, ∑ j ∈ Finset.range (n + 1), |lam k| ^ j := by
      rw [← Fintype.prod_sum fbox, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0)]
      have hk0_term : (∑ j : Fin (n + 1), fbox k0 j) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [fbox]
        · intro j _ hj
          simp [fbox, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hk0_term, one_mul]
      apply Finset.prod_congr rfl; intro k hk
      have hne : k ≠ k0 := Finset.ne_of_mem_erase hk
      have hsub : (∑ j : Fin (n + 1), fbox k j) = ∑ j : Fin (n + 1), |lam k| ^ j.1 := by
        apply Finset.sum_congr rfl; intro j _; simp [fbox, hne]
      rw [hsub, Fin.sum_univ_eq_sum_range]
    rw [hbox_prod] at hsum_box
    have hprod_le : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
        (∀ k ∈ s, 0 ≤ f k) → (∀ k ∈ s, f k ≤ g k) → ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
            (fun k hk => hfg k (Finset.mem_insert_of_mem hk)))
          (Finset.prod_nonneg (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
          (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
    refine le_trans hsum_box (hprod_le _ _ _
      (fun k _ => Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg (lam k)) j)) ?_)
    intro k hk
    have hlt : |lam k| < 1 := hlam_lt k (Finset.ne_of_mem_erase hk)
    have h1sub : 0 < 1 - |lam k| := by linarith
    have hgeom : (∑ j ∈ Finset.range (n + 1), |lam k| ^ j) * (1 - |lam k|) = 1 - |lam k| ^ (n + 1) := by
      have := geom_sum_mul |lam k| (n + 1)
      linarith
    have hle1 : 1 - |lam k| ^ (n + 1) ≤ 1 := by linarith [pow_nonneg (abs_nonneg (lam k)) (n + 1)]
    rw [inv_eq_one_div, le_div_iff₀ h1sub]
    linarith
  rw [hlhs_eq, hrhs_eq] at hint_le
  exact le_trans hstepA (le_trans hint_le (mul_le_mul_of_nonneg_left hgeom_le (by positivity)))

/-! ### 4. Theorem B(2): Trace-Norm Bound & `perm(P_0) ≤ exp 8 * (n! / n^n)` -/

/-- **Theorem B(2) (`perm_P0_le_exp8`, 100% from scratch)**:
For every `m ≥ 23` (`n = m + 1 ≥ 24`) and the symmetric Sinkhorn scaling `d0` of `T0 m`,
`(scaledMatrix (T0 m) d0).permanent ≤ Real.exp 8 * ((m + 1)! / (m + 1)^(m + 1))`. -/
theorem perm_P0_le_exp8 {m : ℕ} (hm : 23 ≤ m) {d0 : Fin (m + 1) → ℝ}
    (hd0 : IsSinkhornScaling (T0 m) d0) :
    (scaledMatrix (T0 m) d0).permanent ≤
      Real.exp 8 * ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
  let n : ℕ := m + 1
  set P0 : Matrix (Fin n) (Fin n) ℝ := scaledMatrix (T0 m) d0
  have hP0_symm : ∀ i j, P0 i j = P0 j i := fun i j => by
    unfold P0 scaledMatrix T0; rw [toeplitzMatrix_symm]; ring
  have hP0_herm : P0.IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hP0_symm j i]
  have hP0_nn : ∀ i j, 0 ≤ P0 i j := fun i j => by
    unfold P0 scaledMatrix
    exact mul_nonneg (mul_nonneg (le_of_lt (hd0.1 i)) (le_of_lt (toeplitzMatrix_pos 1 i j)))
      (le_of_lt (hd0.1 j))
  have hP0_row : ∀ i, ∑ j : Fin n, P0 i j = 1 := fun i => by
    unfold P0 scaledMatrix
    have h := hd0.2 i
    rw [Finset.mul_sum] at h
    simpa only [mul_assoc] using h
  have hP0_col : ∀ j, ∑ i : Fin n, P0 i j = 1 := fun j => by
    have : ∀ i, P0 i j = P0 j i := fun i => hP0_symm i j
    simp_rw [this]; exact hP0_row j
  have hdob : ∀ j k : Fin n, colTV P0 j k ≤ 125 / 128 := dobrushin_P0_le (by omega) hd0
  -- Eigenvector basis U and eigenvalues lam of P0
  let uBasis := hP0_herm.eigenvectorBasis
  let lam : Fin n → ℝ := hP0_herm.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (uBasis k : Fin n → ℝ) i
  have hU_orth : ∀ a b : Fin n, ∑ i : Fin n, U i a * U i b = if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp uBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [U, dotProduct, mul_comm] using h
  have hU_orth_row : ∀ i j : Fin n, ∑ k : Fin n, U i k * U j k = if i = j then 1 else 0 := by
    -- U is unitary (orthogonal), so U * Uᵀ = 1
    have h1 : (hP0_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        star (hP0_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self hP0_herm.eigenvectorUnitary
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h1
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using hij
  have hP0_spec : ∀ i j : Fin n, P0 i j = ∑ k : Fin n, lam k * U i k * U j k := by
    intro i j
    have hsp := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hP0_herm.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hsp
    rw [hsp]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, U, lam, uBasis, Matrix.of_apply]; ring
    · intro l _ hlk; simp [hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hmulVec_u : ∀ k : Fin n, ∀ i : Fin n, ∑ j : Fin n, P0 i j * U j k = lam k * U i k := by
    intro k i
    have h := congrFun (hP0_herm.mulVec_eigenvectorBasis k) i
    simpa [U, lam, Matrix.mulVec, dotProduct] using h
  -- Identify the unique Perron eigenvector k0 with lam k0 = 1 (proportional to 1)
  have hsum_u_zero_of_ne1 : ∀ k : Fin n, lam k ≠ 1 → ∑ i : Fin n, U i k = 0 := by
    intro k hk
    have h1 : lam k * (∑ i : Fin n, U i k) = ∑ i : Fin n, U i k := by
      calc lam k * (∑ i : Fin n, U i k)
          = ∑ i : Fin n, lam k * U i k := Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin n, P0 i j * U j k :=
            Finset.sum_congr rfl (fun i _ => (hmulVec_u k i).symm)
        _ = ∑ j : Fin n, (∑ i : Fin n, P0 i j) * U j k := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
        _ = ∑ j : Fin n, U j k := by simp_rw [hP0_col, one_mul]
    have h2 : (lam k - 1) * (∑ i : Fin n, U i k) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hk)
  -- Every eigenvector with ∑_i U i k = 0 satisfies |lam k| ≤ 125 / 128 < 1!
  have heig_dob : ∀ k : Fin n, ∑ i : Fin n, U i k = 0 → |lam k| ≤ 125 / 128 := by
    intro k hzero
    have hne : ∃ i, U i k ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := hU_orth k k; simp [hall] at h1
    exact eigval_abs_le_dobrushin hdob hne hzero (hmulVec_u k)
  -- Parseval on the constant vector 1: ∑_k (∑_i U i k)^2 = n > 0, so SOME k0 has ∑_i U i k0 ≠ 0!
  have hparseval_one : ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 = (n : ℝ) := by
    calc ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2
        = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, U i k * U j k := by
          apply Finset.sum_congr rfl; intro k _; rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, U i k * U j k := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          exact hU_orth_row i j
      _ = (n : ℝ) := by simp
  have hex_k0 : ∃ k0 : Fin n, lam k0 = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hsum_u_zero_of_ne1 k (hall k)]; norm_num)
    rw [hparseval_one] at h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  rcases hex_k0 with ⟨k0, hk0⟩
  -- For every k ≠ k0, lam k ≠ 1! (Otherwise a linear combination of u_k and u_{k0} is ⊥ 1 with eigenvalue 1!)
  have hne_k0_orth : ∀ k : Fin n, k ≠ k0 → ∑ i : Fin n, U i k = 0 := by
    intro k hk
    by_contra hsum_ne
    have hlamk1 : lam k = 1 := by
      by_contra hne1; exact hsum_ne (hsum_u_zero_of_ne1 k hne1)
    set s1 : ℝ := ∑ i : Fin n, U i k
    set s0 : ℝ := ∑ i : Fin n, U i k0
    let x : Fin n → ℝ := fun i => s0 * U i k - s1 * U i k0
    have hx_orth : ∑ i : Fin n, x i = 0 := by
      dsimp [x]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hx_ne : ∃ i, x i ≠ 0 := by
      by_contra hall; push Not at hall
      have hsq : ∑ i : Fin n, x i * x i = 0 := Finset.sum_eq_zero (fun i _ => by simp [hall i])
      have hexp : ∑ i : Fin n, x i * x i = s0 ^ 2 + s1 ^ 2 := by
        have h1 : ∀ i, x i * x i = s0 ^ 2 * (U i k * U i k) - 2 * s0 * s1 * (U i k * U i k0) +
            s1 ^ 2 * (U i k0 * U i k0) := fun i => by dsimp [x]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [hU_orth, ↓reduceIte, hk]
        ring
      rw [hexp] at hsq
      have : s1 ^ 2 > 0 := sq_pos_of_ne_zero hsum_ne
      nlinarith [sq_nonneg s0]
    have hx_eig : ∀ i, ∑ j, P0 i j * x j = 1 * x i := by
      intro i
      have h1 : (∑ j, P0 i j * x j) = s0 * (∑ j, P0 i j * U j k) - s1 * (∑ j, P0 i j * U j k0) := by
        dsimp [x]
        have : ∀ j, P0 i j * (s0 * U j k - s1 * U j k0) =
            s0 * (P0 i j * U j k) - s1 * (P0 i j * U j k0) := fun j => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hmulVec_u k i, hmulVec_u k0 i, hlamk1, hk0]; dsimp [x]; ring
    have hle := eigval_abs_le_dobrushin hdob hx_ne hx_orth hx_eig
    norm_num at hle
  have hlam_dob : ∀ k ∈ Finset.univ.erase k0, |lam k| ≤ 125 / 128 := fun k hk =>
    heig_dob k (hne_k0_orth k (Finset.ne_of_mem_erase hk))
  -- Also U · k0 is ± (1 / √n) • 1, so (U i k0)^2 = 1 / n
  have hu0_const : ∀ i : Fin n, U i k0 ^ 2 = 1 / (n : ℝ) := by
    have hsum0_sq : (∑ i : Fin n, U i k0) ^ 2 = (n : ℝ) := by
      rw [← hparseval_one]; symm
      rw [Finset.sum_eq_single k0]
      · intro k _ hk; rw [hne_k0_orth k hk]; norm_num
      · intro h; exact absurd (Finset.mem_univ k0) h
    have hvar : ∑ i : Fin n, (U i k0 - (∑ j : Fin n, U j k0) / (n : ℝ)) ^ 2 = 0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h1 : ∀ i, (U i k0 - (∑ j, U j k0) / (n : ℝ)) ^ 2 =
          U i k0 * U i k0 - 2 * ((∑ j, U j k0) / (n : ℝ)) * U i k0 +
          ((∑ j, U j k0) / (n : ℝ)) ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [hU_orth k0 k0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hn_pos]
      nlinarith [hsum0_sq]
    intro i
    have hi0 : (U i k0 - (∑ j : Fin n, U j k0) / (n : ℝ)) ^ 2 = 0 := by
      have hnn : ∀ j : Fin n, 0 ≤ (U j k0 - (∑ l, U l k0) / (n : ℝ)) ^ 2 := fun _ => sq_nonneg _
      have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      linarith [hnn i]
    have heq : U i k0 = (∑ j : Fin n, U j k0) / (n : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [heq, div_pow, hsum0_sq]
    field_simp [ne_of_gt hn_pos]
  -- Now prove the trace-norm bound ∑_{k ≠ k0} |lam k| ≤ 1 + 24 / n via Q = D0 A0 D0!
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d0 i * (natDist i.1 j.1 : ℝ) * d0 j
  have hQ_symm : ∀ i j, Q i j = Q j i := fun i j => by
    dsimp [Q]; rw [natDist_comm]; ring
  have hQ_herm : Q.IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hQ_symm j i]
  have hP0_decomp : ∀ i j, P0 i j = Q i j + if i = j then d0 i ^ 2 else 0 := by
    intro i j
    dsimp [P0, scaledMatrix, Q]
    rw [T0_apply]
    by_cases h : i = j
    · subst h; simp [natDist_self]; ring
    · simp [h]
  -- Spectral decomposition of Q: eigenvalues μ and orthonormal eigenvectors W
  let wBasis := hQ_herm.eigenvectorBasis
  let μ : Fin n → ℝ := hQ_herm.eigenvalues
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r => (wBasis r : Fin n → ℝ) i
  have hW_orth : ∀ a b : Fin n, ∑ i : Fin n, W i a * W i b = if a = b then 1 else 0 := by
    intro a b
    have h := orthonormal_iff_ite.mp wBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [W, dotProduct, mul_comm] using h
  have hQ_quad : ∀ x : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j) =
      ∑ r : Fin n, μ r * (∑ i : Fin n, x i * W i r) ^ 2 := by
    intro x
    have hQ_spec : ∀ i j : Fin n, Q i j = ∑ r : Fin n, μ r * W i r * W j r := by
      intro i j
      have hsp := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hQ_herm.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
        Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hsp
      rw [hsp]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, W, μ, wBasis, Matrix.of_apply]; ring
      · intro l _ hlr; simp [hlr]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp_rw [hQ_spec]
    have h1 : ∀ i j, x i * (∑ r : Fin n, μ r * W i r * W j r) * x j =
        ∑ r : Fin n, μ r * (x i * W i r) * (x j * W j r) := by
      intro i j; rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    simp_rw [h1]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  -- Sylvester inertia (10 lines!): at most ONE r has μ r > 0!
  have hQ_cnd : ∀ x : Fin n → ℝ, ∑ i : Fin n, d0 i * x i = 0 →
      ∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j ≤ 0 := by
    intro x hx
    have h := abs_diff_cnd (x := fun i => d0 i * x i) hx
    have heq : (∑ i : Fin n, ∑ j : Fin n, x i * Q i j * x j) =
        ∑ i : Fin n, ∑ j : Fin n, (d0 i * x i) * (d0 j * x j) * (natDist i.1 j.1 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; dsimp [Q]; ring
    have hnn : 0 ≤ ∑ k ∈ Finset.range n, (∑ i : Fin n, if i.1 ≤ k then d0 i * x i else 0) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hQ_at_most_one_pos : ∀ r₁ r₂ : Fin n, 0 < μ r₁ → 0 < μ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2
    by_contra hne
    set c₁ : ℝ := ∑ i : Fin n, d0 i * W i r₁
    set c₂ : ℝ := ∑ i : Fin n, d0 i * W i r₂
    let x : Fin n → ℝ := fun i => c₂ * W i r₁ - c₁ * W i r₂
    have hx_orth : ∑ i : Fin n, d0 i * x i = 0 := by
      have : ∀ i, d0 i * x i = c₂ * (d0 i * W i r₁) - c₁ * (d0 i * W i r₂) := fun i => by dsimp [x]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hx_quad_le : ∑ r : Fin n, μ r * (∑ i : Fin n, x i * W i r) ^ 2 ≤ 0 := by
      rw [← hQ_quad x]; exact hQ_cnd x hx_orth
    have hinner_x : ∀ r : Fin n, ∑ i : Fin n, x i * W i r =
        (if r₁ = r then c₂ else 0) - (if r₂ = r then c₁ else 0) := by
      intro r
      have : ∀ i, x i * W i r = c₂ * (W i r₁ * W i r) - c₁ * (W i r₂ * W i r) := fun i => by dsimp [x]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hW_orth r₁ r, hW_orth r₂ r]
      split_ifs <;> ring
    have hsum_val : ∑ r : Fin n, μ r * (∑ i : Fin n, x i * W i r) ^ 2 = μ r₁ * c₂ ^ 2 + μ r₂ * c₁ ^ 2 := by
      simp_rw [hinner_x]
      have hterm : ∀ r : Fin n, μ r * ((if r₁ = r then c₂ else 0) - (if r₂ = r then c₁ else 0)) ^ 2 =
          (if r = r₁ then μ r₁ * c₂ ^ 2 else 0) + (if r = r₂ then μ r₂ * c₁ ^ 2 else 0) := by
        intro r
        by_cases hr1 : r = r₁
        · subst hr1; simp [hne, Ne.symm hne]
        · by_cases hr2 : r = r₂
          · subst hr2; simp [hr1, Ne.symm hr1]
          · simp [hr1, hr2, Ne.symm hr1, Ne.symm hr2]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsum_val] at hx_quad_le
    -- If c₁ = 0 then W · r₁ itself is ⊥ d0, contradicting hQ_cnd
    by_cases hc1 : c₁ = 0
    · have hquad1 : ∑ r : Fin n, μ r * (∑ i : Fin n, W i r₁ * W i r) ^ 2 ≤ 0 := by
        rw [← hQ_quad (W · r₁)]; exact hQ_cnd (W · r₁) hc1
      simp_rw [hW_orth r₁] at hquad1
      have : (∑ r : Fin n, μ r * (if r₁ = r then (1 : ℝ) else 0) ^ 2) = μ r₁ := by
        rw [Finset.sum_eq_single r₁]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ r₁) h
      linarith
    · have : 0 < μ r₂ * c₁ ^ 2 := mul_pos h2 (sq_pos_of_ne_zero hc1)
      nlinarith [sq_nonneg c₂]
  -- Bound ∑ d0_i^2 ≤ 16 / n
  have hsum_d0_sq : ∑ i : Fin n, d0 i ^ 2 ≤ 16 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hd_lt : ∀ i : Fin n, d0 i < 8 / (n : ℝ) := d_lt_eight_div_n (by omega : 1 ≤ m) 1 hd0
    have hd_sum : ∑ i : Fin n, d0 i ≤ 2 := sum_d_le_two 1 hd0
    calc ∑ i : Fin n, d0 i ^ 2
        = ∑ i : Fin n, d0 i * d0 i := by apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i : Fin n, (8 / (n : ℝ)) * d0 i :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le_of_lt (hd_lt i)) (le_of_lt (hd0.1 i)))
      _ = (8 / (n : ℝ)) * ∑ i : Fin n, d0 i := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 / (n : ℝ)) * 2 := mul_le_mul_of_nonneg_left hd_sum (by positivity)
      _ = 16 / (n : ℝ) := by ring
  -- Evaluate u0ᵀ Q u0 = 1 - (1 / n) * ∑ d0_i^2 > 0, so SOME r0 has μ r0 > 0!
  have hu0_Q : ∑ r : Fin n, μ r * (∑ i : Fin n, U i k0 * W i r) ^ 2 =
      1 - (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by
    rw [← hQ_quad (U · k0)]
    have hP_val : ∑ i : Fin n, ∑ j : Fin n, U i k0 * P0 i j * U j k0 = 1 := by
      have h1 : ∀ i, ∑ j : Fin n, U i k0 * P0 i j * U j k0 = U i k0 * (∑ j, P0 i j * U j k0) := by
        intro i; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [h1, hmulVec_u k0, hk0, one_mul]
      simp [hU_orth k0 k0]
    have hdiff : (∑ i : Fin n, ∑ j : Fin n, U i k0 * P0 i j * U j k0) =
        (∑ i : Fin n, ∑ j : Fin n, U i k0 * Q i j * U j k0) +
        (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by
      simp_rw [hP0_decomp]
      have h1 : ∀ i j, U i k0 * (Q i j + if i = j then d0 i ^ 2 else 0) * U j k0 =
          U i k0 * Q i j * U j k0 + if i = j then U i k0 ^ 2 * d0 i ^ 2 else 0 := by
        intro i j; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hu0_const, ← Finset.mul_sum]
    linarith
  have hex_r0 : ∃ r0 : Fin n, 0 < μ r0 := by
    by_contra hall; push Not at hall
    have hle0 : ∑ r : Fin n, μ r * (∑ i : Fin n, U i k0 * W i r) ^ 2 ≤ 0 :=
      Finset.sum_nonpos (fun r _ => mul_nonpos_of_nonpos_of_nonneg (hall r) (sq_nonneg _))
    rw [hu0_Q] at hle0
    have hn_ge24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 24 ≤ n by omega)
    have h1 : (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
      calc (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2
          ≤ (1 / (n : ℝ)) * (16 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_d0_sq (by positivity)
        _ = 16 / (n : ℝ) ^ 2 := by ring
    have h2 : (16 : ℝ) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  rcases hex_r0 with ⟨r0, hr0_pos⟩
  have hμ_nonpos : ∀ r : Fin n, r ≠ r0 → μ r ≤ 0 := fun r hr => by
    by_contra hgt; push Not at hgt; exact hr (hQ_at_most_one_pos r r0 hgt hr0_pos)
  -- μ r0 ≤ 1 (since w_{r0}ᵀ P0 w_{r0} ≤ 1)
  have hμ_le1 : μ r0 ≤ 1 := by
    have hquad_P0 : ∑ i : Fin n, ∑ j : Fin n, W i r0 * P0 i j * W j r0 ≤ 1 := by
      -- Since P0 is symmetric doubly stochastic, wᵀ P0 w = ∑_k lam k ⟨w, u_k⟩^2 ≤ ∑_k ⟨w, u_k⟩^2 = 1
      have hlam_le1 : ∀ k : Fin n, lam k ≤ 1 := by
        intro k
        by_cases hk : k = k0
        · rw [hk, hk0]
        · have := hlam_dob k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          linarith [le_abs_self (lam k)]
      have hspec : (∑ i : Fin n, ∑ j : Fin n, W i r0 * P0 i j * W j r0) =
          ∑ k : Fin n, lam k * (∑ i : Fin n, W i r0 * U i k) ^ 2 := by
        simp_rw [hP0_spec]
        have h1 : ∀ i j, W i r0 * (∑ k : Fin n, lam k * U i k * U j k) * W j r0 =
            ∑ k : Fin n, lam k * (W i r0 * U i k) * (W j r0 * U j k) := by
          intro i j; rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
        simp_rw [h1]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hpars : ∑ k : Fin n, (∑ i : Fin n, W i r0 * U i k) ^ 2 = 1 := by
        calc ∑ k : Fin n, (∑ i : Fin n, W i r0 * U i k) ^ 2
            = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (W i r0 * W j r0) * (U i k * U j k) := by
              apply Finset.sum_congr rfl; intro k _; rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ i : Fin n, ∑ j : Fin n, (W i r0 * W j r0) * (∑ k : Fin n, U i k * U j k) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]
          _ = ∑ i : Fin n, W i r0 * W i r0 := by
              simp_rw [hU_orth_row]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (Finset.mem_univ i) h
          _ = 1 := by simp [hW_orth r0 r0]
      rw [hspec, ← hpars]
      apply Finset.sum_le_sum; intro k _
      have := hlam_le1 k
      nlinarith [sq_nonneg (∑ i : Fin n, W i r0 * U i k)]
    have hQ_val : ∑ i : Fin n, ∑ j : Fin n, W i r0 * Q i j * W j r0 = μ r0 := by
      rw [hQ_quad (W · r0)]
      simp_rw [hW_orth r0]
      rw [Finset.sum_eq_single r0]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ r0) h
    have hdiag_nn : 0 ≤ ∑ i : Fin n, W i r0 ^ 2 * d0 i ^ 2 :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, W i r0 * P0 i j * W j r0) =
        (∑ i : Fin n, ∑ j : Fin n, W i r0 * Q i j * W j r0) +
        ∑ i : Fin n, W i r0 ^ 2 * d0 i ^ 2 := by
      simp_rw [hP0_decomp]
      have h1 : ∀ i j, W i r0 * (Q i j + if i = j then d0 i ^ 2 else 0) * W j r0 =
          W i r0 * Q i j * W j r0 + if i = j then W i r0 ^ 2 * d0 i ^ 2 else 0 := by
        intro i j; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith
  -- Parseval on w_{r0} in basis U: ∑_{k ≠ k0} ⟨u_k, w_{r0}⟩^2 = 1 - ⟨u_{k0}, w_{r0}⟩^2 ≤ (1/n) ∑ d0_i^2!
  have hproj_bound : ∑ k ∈ Finset.univ.erase k0, (∑ i : Fin n, U i k * W i r0) ^ 2 ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by
    have hpars : ∑ k : Fin n, (∑ i : Fin n, U i k * W i r0) ^ 2 = 1 := by
      calc ∑ k : Fin n, (∑ i : Fin n, U i k * W i r0) ^ 2
          = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (W i r0 * W j r0) * (U i k * U j k) := by
            apply Finset.sum_congr rfl; intro k _; rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i : Fin n, ∑ j : Fin n, (W i r0 * W j r0) * (∑ k : Fin n, U i k * U j k) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
        _ = ∑ i : Fin n, W i r0 * W i r0 := by
            simp_rw [hU_orth_row]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ i) h
        _ = 1 := by simp [hW_orth r0 r0]
    have h1 : 1 - (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 ≤
        (∑ i : Fin n, U i k0 * W i r0) ^ 2 := by
      rw [← hu0_Q, ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
      have hrest : ∑ r ∈ Finset.univ.erase r0, μ r * (∑ i : Fin n, U i k0 * W i r) ^ 2 ≤ 0 :=
        Finset.sum_nonpos (fun r hr =>
          mul_nonpos_of_nonpos_of_nonneg (hμ_nonpos r (Finset.ne_of_mem_erase hr)) (sq_nonneg _))
      nlinarith [sq_nonneg (∑ i : Fin n, U i k0 * W i r0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)] at hpars
    linarith
  -- Trace identity: ∑_k lam k = ∑_i P0 i i = ∑_i d0_i^2
  have htr : ∑ k : Fin n, lam k = ∑ i : Fin n, d0 i ^ 2 := by
    calc ∑ k : Fin n, lam k
        = ∑ k : Fin n, lam k * (∑ i : Fin n, U i k * U i k) := by
          apply Finset.sum_congr rfl; intro k _; simp [hU_orth k k]
      _ = ∑ i : Fin n, ∑ k : Fin n, lam k * U i k * U i k := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ i : Fin n, P0 i i := Finset.sum_congr rfl (fun i _ => (hP0_spec i i).symm)
      _ = ∑ i : Fin n, d0 i ^ 2 := by
          apply Finset.sum_congr rfl; intro i _; rw [hP0_decomp]
          dsimp [Q]; simp [natDist_self]
  -- Pointwise |lam k| ≤ 2 * a_k - lam k where a_k = μ r0 * ⟨u_k, w_{r0}⟩^2 + ∑_i d0_i^2 (U i k)^2!
  have htr_norm : ∑ k ∈ Finset.univ.erase k0, |lam k| ≤ 1 + 24 / (n : ℝ) := by
    have hlam_abs_le : ∀ k : Fin n,
        |lam k| ≤ 2 * (μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 +
          ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2) - lam k := by
      intro k
      have hlam_eq : lam k =
          (μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 + ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2) -
          (∑ r ∈ Finset.univ.erase r0, (-μ r) * (∑ i : Fin n, U i k * W i r) ^ 2) := by
        have hP_u : ∑ i : Fin n, ∑ j : Fin n, U i k * P0 i j * U j k = lam k := by
          have h1 : ∀ i, ∑ j : Fin n, U i k * P0 i j * U j k = U i k * (∑ j, P0 i j * U j k) := by
            intro i; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          simp_rw [h1, hmulVec_u k]
          calc ∑ i : Fin n, U i k * (lam k * U i k)
              = lam k * ∑ i : Fin n, U i k * U i k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
            _ = lam k := by simp [hU_orth k k]
        have hsplit : (∑ i : Fin n, ∑ j : Fin n, U i k * P0 i j * U j k) =
            (∑ i : Fin n, ∑ j : Fin n, U i k * Q i j * U j k) +
            ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2 := by
          simp_rw [hP0_decomp]
          have h1 : ∀ i j, U i k * (Q i j + if i = j then d0 i ^ 2 else 0) * U j k =
              U i k * Q i j * U j k + if i = j then d0 i ^ 2 * U i k ^ 2 else 0 := by
            intro i j; split_ifs with h
            · subst h; ring
            · ring
          simp_rw [h1, Finset.sum_add_distrib]
          congr 1; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← hP_u, hsplit, hQ_quad (U · k), ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
        have hneg : ∑ r ∈ Finset.univ.erase r0, (-μ r) * (∑ i : Fin n, U i k * W i r) ^ 2 =
            -(∑ r ∈ Finset.univ.erase r0, μ r * (∑ i : Fin n, U i k * W i r) ^ 2) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _; ring
        linarith
      set a := μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 + ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2
      set b := ∑ r ∈ Finset.univ.erase r0, (-μ r) * (∑ i : Fin n, U i k * W i r) ^ 2
      have ha_nn : 0 ≤ a := add_nonneg (mul_nonneg (le_of_lt hr0_pos) (sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => by positivity))
      have hb_nn : 0 ≤ b := Finset.sum_nonneg (fun r hr =>
        mul_nonneg (neg_nonneg.mpr (hμ_nonpos r (Finset.ne_of_mem_erase hr))) (sq_nonneg _))
      have habs : |a - b| ≤ a + b := by
        rw [abs_le]; constructor <;> linarith
      rw [hlam_eq]; linarith
    have hsum_neg_lam : ∑ k ∈ Finset.univ.erase k0, (-lam k) = 1 - ∑ i : Fin n, d0 i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0] at htr
      rw [Finset.sum_neg_distrib]; linarith
    have hsum_diag : ∑ k ∈ Finset.univ.erase k0, ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2 ≤
        ∑ i : Fin n, d0 i ^ 2 := by
      calc ∑ k ∈ Finset.univ.erase k0, ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2
          ≤ ∑ k : Fin n, ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        _ = ∑ i : Fin n, d0 i ^ 2 * (∑ k : Fin n, U i k * U i k) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ = ∑ i : Fin n, d0 i ^ 2 := by
            apply Finset.sum_congr rfl; intro i _; simp [hU_orth_row i i]
    have hsum_a : ∑ k ∈ Finset.univ.erase k0,
        (μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 + ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2) ≤
        (1 + 1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : μ r0 * ∑ k ∈ Finset.univ.erase k0, (∑ i : Fin n, U i k * W i r0) ^ 2 ≤
          (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 :=
        calc μ r0 * ∑ k ∈ Finset.univ.erase k0, (∑ i : Fin n, U i k * W i r0) ^ 2
            ≤ 1 * ∑ k ∈ Finset.univ.erase k0, (∑ i : Fin n, U i k * W i r0) ^ 2 :=
              mul_le_mul_of_nonneg_right hμ_le1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          _ = ∑ k ∈ Finset.univ.erase k0, (∑ i : Fin n, U i k * W i r0) ^ 2 := one_mul _
          _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := hproj_bound
      linarith
    have hstep1 : ∑ k ∈ Finset.univ.erase k0, |lam k| ≤
        1 + (1 + 2 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by
      calc ∑ k ∈ Finset.univ.erase k0, |lam k|
          ≤ ∑ k ∈ Finset.univ.erase k0,
              (2 * (μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 +
                ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2) + (-lam k)) :=
            Finset.sum_le_sum (fun k _ => by linarith [hlam_abs_le k])
        _ = 2 * (∑ k ∈ Finset.univ.erase k0,
              (μ r0 * (∑ i : Fin n, U i k * W i r0) ^ 2 +
                ∑ i : Fin n, d0 i ^ 2 * U i k ^ 2)) +
            ∑ k ∈ Finset.univ.erase k0, (-lam k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 * ((1 + 1 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2) + (1 - ∑ i : Fin n, d0 i ^ 2) := by
            linarith [hsum_a, hsum_neg_lam]
        _ = 1 + (1 + 2 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 := by ring
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    have hcoef_le : 1 + 2 / (n : ℝ) ≤ 3 / 2 := by
      have : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hprod_le : (1 + 2 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2 ≤ 24 / (n : ℝ) := by
      calc (1 + 2 / (n : ℝ)) * ∑ i : Fin n, d0 i ^ 2
          ≤ (3 / 2 : ℝ) * (16 / (n : ℝ)) :=
            mul_le_mul hcoef_le hsum_d0_sq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
        _ = 24 / (n : ℝ) := by ring
    linarith
  -- Combine wick_amgm_bound + prod_inv_one_sub_le_exp8!
  have hwick := wick_amgm_bound (Nat.succ_pos m) P0 U lam k0 hU_orth hP0_spec
    (by simp [hk0]) (fun k hk => lt_of_le_of_lt (hlam_dob k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)) (by norm_num))
  let lam' : Fin m → ℝ := fun j => lam (k0.succAbove j)
  have hlam'_max : ∀ j : Fin m, |lam' j| ≤ 125 / 128 := fun j =>
    hlam_dob (k0.succAbove j) (Finset.mem_erase.mpr ⟨Fin.succAbove_ne k0 j, Finset.mem_univ _⟩)
  have hlam'_sum_eq : ∑ j : Fin m, |lam' j| = ∑ k ∈ Finset.univ.erase k0, |lam k| := by
    refine Finset.sum_bij (fun j _ => k0.succAbove j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k0 j, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Fin.succAbove_right_injective h
    · intro k hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk)
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _; rfl
  have hlam'_sum : ∑ j : Fin m, |lam' j| ≤ 2 := by
    rw [hlam'_sum_eq]
    have hn_ge24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 24 ≤ n by omega)
    have h24 : 24 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn_ge24
    linarith
  have hprod_eq : ∏ k ∈ Finset.univ.erase k0, (1 - |lam k|)⁻¹ = ∏ j : Fin m, (1 - |lam' j|)⁻¹ := by
    symm
    refine Finset.prod_bij (fun j _ => k0.succAbove j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k0 j, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Fin.succAbove_right_injective h
    · intro k hk
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk)
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro _ _; rfl
  have hexp8 : ∏ k ∈ Finset.univ.erase k0, (1 - |lam k|)⁻¹ ≤ Real.exp 8 := by
    rw [hprod_eq]
    exact prod_inv_one_sub_le_exp8 hlam'_max hlam'_sum
  have hfac_nn : 0 ≤ (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by positivity
  calc P0.permanent
      ≤ ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * ∏ k ∈ Finset.univ.erase k0, (1 - |lam k|)⁻¹ := hwick
    _ ≤ ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * Real.exp 8 :=
        mul_le_mul_of_nonneg_left hexp8 hfac_nn
    _ = Real.exp 8 * ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) := by ring

/-! ### 5. 100% Unconditional Theorem B(3): Global Regime Elimination -/

/-- **100% UNCONDITIONAL Theorem B(3) (Global Regime Elimination for OEIS A374140)**:
For EVERY integer `m ≥ 23` (matrix size `n = m + 1 ≥ 24`) and EVERY permutation
`π : Equiv.Perm (Fin m)` with quadratic displacement `16 * (m + 1)^2 < quadDisp π`,
`(T0 m).permanent < (toeplitzMatrix π).permanent`.

Proved with **ZERO** `sorry`, **ZERO** custom axioms, and **ZERO** external `Prop` hypotheses
(discharging `HLP371`, `IsSinkhornScaling`, `EgorychevFalikman`, and `perm_P0_le_exp8` internally)! -/
theorem global_regime_elimination_unconditional {m : ℕ} (hm : 23 ≤ m) (π : Equiv.Perm (Fin m))
    (hDelta : 16 * ((m + 1 : ℕ) : ℤ) ^ 2 < quadDisp π) :
    (T0 m).permanent < (toeplitzMatrix π).permanent := by
  obtain ⟨d0, hd0⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm (m := m) 1) (toeplitzMatrix_pos 1)
  obtain ⟨d, hd⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm π) (toeplitzMatrix_pos π)
  exact global_regime_elimination (by omega : 1 ≤ m) (hlp371_proved m)
    (egorychev_falikman_proved (m + 1)) hd0 (perm_P0_le_exp8 hm hd0) π hd hDelta

end ToeplitzPerm
