import ToeplitzPerm.SinkhornBounds
import ToeplitzPerm.GlobalElimination
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Complete From-Scratch Proof of van der Waerden's Conjecture (Gurvits 2008)

We prove Gurvits' permanent–capacity inequality and the Egorychev–Falikman / van der Waerden
theorem completely from first principles (zero `sorry`, zero custom axioms):
* `gurvits_perm_ge_cap`: for every `n` and every entrywise-nonnegative `n × n` matrix `A`
  with positive row sums, `(n! / n^n) * cap A ≤ A.permanent`.
* `egorychev_falikman_proved`: for every `n`, `EgorychevFalikman n` holds unconditionally.
-/

open Finset BigOperators Polynomial Filter Topology

namespace ToeplitzPerm

/-! ### 0. Elementary Sum / Product Utility Lemmas -/

private lemma vdw_continuous_sum {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {s : Finset β} {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x => ∑ b ∈ insert a t, f b x) = fun x => f a x + ∑ b ∈ t, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma vdw_tendsto_sum {α β M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {l : Filter α} {s : Finset β} {f : β → α → M} {g : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (nhds (g b))) :
    Tendsto (fun x => ∑ b ∈ s, f b x) l (nhds (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    have heq : (fun x => ∑ b ∈ insert a t, f b x) = fun x => f a x + ∑ b ∈ t, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma vdw_poly_sum_coeff {R β : Type*} [Semiring R] (s : Finset β)
    (f : β → Polynomial R) (k : ℕ) :
    (∑ b ∈ s, f b).coeff k = ∑ b ∈ s, (f b).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha]

private lemma vdw_continuous_prod {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [CommMonoid M] [ContinuousMul M] {s : Finset β} {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∏ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x => ∏ b ∈ insert a t, f b x) = fun x => f a x * ∏ b ∈ t, f b x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma vdw_finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih => simp [Finset.sum_insert hx, ih]

private lemma vdw_finsupp_mapDomain_sum {ι α β M : Type*} [AddCommMonoid M] (g : α → β)
    (s : Finset ι) (f : ι → α →₀ M) :
    Finsupp.mapDomain g (∑ i ∈ s, f i) = ∑ i ∈ s, Finsupp.mapDomain g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.mapDomain_zero]
  | @insert x t hx ih => simp [Finset.sum_insert hx, Finsupp.mapDomain_add, ih]

private lemma vdw_finsupp_prod_nonneg {α : Type*} {e : α →₀ ℕ} {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ e.support, 0 ≤ f a (e a)) : 0 ≤ e.prod f :=
  Finset.prod_nonneg hf

private lemma vdw_weight_one_eq_sum {k : ℕ} (d : Fin k →₀ ℕ) :
    Finsupp.weight (1 : Fin k → ℕ) d = d.sum (fun _ n => n) := by
  simp [Finsupp.weight, Finsupp.linearCombination_apply, smul_eq_mul]

private lemma vdw_mapDomain_castSucc_apply {k : ℕ} (d : Fin k →₀ ℕ) (j : Fin k) :
    Finsupp.mapDomain Fin.castSucc d (Fin.castSucc j) = d j := by
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  by_cases hj : j ∈ d.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Fin.castSucc_injective k h.symm))
    · intro hnot; exact absurd hj hnot
  · rw [Finsupp.notMem_support_iff.mp hj]
    apply Finset.sum_eq_zero; intro b hb
    have hne : b ≠ j := fun h => hj (h ▸ hb)
    exact Finsupp.single_eq_of_ne (fun h => hne (Fin.castSucc_injective k h.symm))

private lemma vdw_monomial_prod_X {n : ℕ} (f : Fin n → Fin n) :
    (∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 := by
  have hgen : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact hgen Finset.univ

private lemma vdw_rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma vdw_aeval_one_eq_eval_one {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) p =
      ((MvPolynomial.eval (fun _ : Fin k => (1 : ℝ)) p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq => simp [hq]

private lemma vdw_isHomogeneous_sum_eq {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hhom : p.IsHomogeneous d) {e : Fin k →₀ ℕ} (he : e ∈ p.support) :
    e.sum (fun _ n => n) = d := by
  have h := hhom (MvPolynomial.mem_support_iff.mp he)
  simpa [Finsupp.weight, Finsupp.linearCombination_apply, smul_eq_mul] using h

private lemma vdw_mapDomain_last_eq_zero {k : ℕ} (d : Fin k →₀ ℕ) :
    Finsupp.mapDomain Fin.castSucc d (Fin.last k) = 0 :=
  Finsupp.mapDomain_of_notMem_range d (Fin.last k) (fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj)

private lemma vdw_prod_snoc {k : ℕ} {R : Type*} [CommSemiring R]
    (e : Fin (k + 1) →₀ ℕ) (v : Fin k → R) (w : R) :
    (e.prod fun i n => (Fin.snoc (α := fun _ => R) v w i) ^ n) =
      w ^ e (Fin.last k) *
      ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
        fun j n => v j ^ n) := by
  have h1 : (e.prod fun i n => (Fin.snoc (α := fun _ => R) v w i) ^ n) =
      ∏ i : Fin (k + 1), (Fin.snoc (α := fun _ => R) v w i) ^ e i := by
    unfold Finsupp.prod
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  have h2 : ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
        fun j n => v j ^ n) =
      ∏ j : Fin k, v j ^ e (Fin.castSucc j) := by
    unfold Finsupp.prod
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have : e (Fin.castSucc j) = 0 := by
      simpa [Finsupp.comapDomain_apply] using Finsupp.notMem_support_iff.mp hj
    simp [this]
  rw [h1, h2, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-! ### 1. Univariate Complex Factorization, Gauss–Lucas, and Projective Hurwitz -/

/-- Logarithmic derivative of a product of linear factors `∏ (X - C r)`. -/
private lemma deriv_prod_linear_eval (s : Multiset ℂ) (w : ℂ) (hw : ∀ r ∈ s, w ≠ r) :
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.derivative.eval w /
      (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval w =
    (s.map (fun r => (w - r)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hwa : w ≠ a := hw a (Multiset.mem_cons_self a t)
    have hwt : ∀ r ∈ t, w ≠ r := fun r hr => hw r (Multiset.mem_cons_of_mem hr)
    have hP_ne : (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval w ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      rcases Multiset.mem_map.mp h0 with ⟨p, hp, hpe⟩
      rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpe
      exact hwt r hr hpe
    have hwa_sub : w - a ≠ 0 := sub_ne_zero.mpr hwa
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [add_div, div_mul_eq_div_div_swap, div_self hP_ne, one_div,
      mul_div_mul_left _ _ hwa_sub, ih hwt]

private lemma multiset_sum_nonpos {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (hs a (Multiset.mem_cons_self a t))
      (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)))

/-- **Univariate Gauss–Lucas for the upper half-plane**:
If `f : Polynomial ℂ` has degree `≥ 1` and no roots in `{Im(w) > 0}`, then `f.derivative`
also has no roots in `{Im(w) > 0}`. -/
theorem poly_deriv_no_root_upperHalf {f : Polynomial ℂ} (hdeg : 1 ≤ f.natDegree)
    (hstab : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → f.derivative.eval w ≠ 0 := by
  intro w hw
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hdeg
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hsplit := (IsAlgClosed.splits f).eq_prod_roots
  have hcard : f.roots.card = f.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits f)).symm
  have hroots_im : ∀ r ∈ f.roots, r.im ≤ 0 := by
    intro r hr; by_contra hgt; push Not at hgt
    exact hstab r hgt ((Polynomial.mem_roots hf_ne).mp hr)
  have hwr_ne : ∀ r ∈ f.roots, w ≠ r := by
    intro r hr heq; have := hroots_im r hr; rw [← heq] at this; linarith
  have hlogderiv : f.derivative.eval w / f.eval w = (f.roots.map (fun r => (w - r)⁻¹)).sum := by
    conv_lhs => rw [hsplit]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_div_mul_left _ _ hlc_ne]
    exact deriv_prod_linear_eval f.roots w hwr_ne
  have him_neg : ((f.roots.map (fun r => (w - r)⁻¹)).sum).im < 0 := by
    have him_term : ∀ r ∈ f.roots, ((w - r)⁻¹).im < 0 := by
      intro r hr
      have hsub_im : 0 < (w - r).im := by simp only [Complex.sub_im]; linarith [hroots_im r hr]
      have hnsq : 0 < Complex.normSq (w - r) :=
        Complex.normSq_pos.mpr (sub_ne_zero.mpr (hwr_ne r hr))
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsub_im) hnsq
    have hne : f.roots ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hne
    have hsum_im : ∀ (s : Multiset ℂ), (s.sum).im = (s.map Complex.im).sum := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih]
    rw [hsum_im, Multiset.map_map]
    rw [← Multiset.cons_erase hr0, Multiset.map_cons, Multiset.sum_cons]
    have hrest_le : ((f.roots.erase r0).map (Complex.im ∘ fun r => (w - r)⁻¹)).sum ≤ 0 := by
      apply multiset_sum_nonpos
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact le_of_lt (him_term r (Multiset.mem_of_mem_erase hr))
    have hr0_neg : ((Complex.im ∘ fun r => (w - r)⁻¹) r0) < 0 := him_term r0 hr0
    linarith
  intro h0
  rw [h0, zero_div] at hlogderiv
  have : (0 : ℂ).im = ((f.roots.map (fun r => (w - r)⁻¹)).sum).im := congrArg Complex.im hlogderiv
  simp only [Complex.zero_im] at this
  linarith

/-- Projective linear-factor polynomial `∏ j : Fin d, (C (u j) * X - C (v j))`. -/
private noncomputable def projPoly {d : ℕ} (x : Fin d → ℝ × ℂ) : Polynomial ℂ :=
  ∏ j : Fin d, (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2)

private lemma continuous_projPoly_coeff {d : ℕ} (k : ℕ) :
    Continuous (fun x : Fin d → ℝ × ℂ => (projPoly x).coeff k) := by
  have hgen : ∀ (s : Finset (Fin d)) (m : ℕ),
      Continuous (fun x : Fin d → ℝ × ℂ =>
        (∏ j ∈ s, (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2)).coeff m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro m; simp only [Finset.prod_empty]; exact continuous_const
    | @insert a t ha ih =>
      intro m
      have heq : (fun x : Fin d → ℝ × ℂ =>
            (∏ j ∈ insert a t, (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2)).coeff m) =
          (fun x : Fin d → ℝ × ℂ =>
            ∑ p ∈ Finset.antidiagonal m,
              ((Polynomial.C ((x a).1 : ℂ) * Polynomial.X - Polynomial.C (x a).2).coeff p.1) *
              ((∏ j ∈ t, (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2)).coeff p.2)) := by
        ext x; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      rw [heq]
      refine vdw_continuous_sum (s := Finset.antidiagonal m) fun p _ => Continuous.mul ?_ (ih p.2)
      have hlin : (fun x : Fin d → ℝ × ℂ =>
          (Polynomial.C ((x a).1 : ℂ) * Polynomial.X - Polynomial.C (x a).2).coeff p.1) =
          match p.1 with
          | 0 => fun x => -(x a).2
          | 1 => fun x => ((x a).1 : ℂ)
          | _ + 2 => fun _ => 0 := by
        ext x
        cases p.1 with
        | zero => simp [Polynomial.coeff_C, Polynomial.coeff_X]
        | succ n =>
          cases n with
          | zero => simp [Polynomial.coeff_C, Polynomial.coeff_X]
          | succ n' => simp [Polynomial.coeff_C, Polynomial.coeff_X]
      rw [hlin]
      cases p.1 with
      | zero => exact (continuous_snd.comp (continuous_apply a)).neg
      | succ n =>
        cases n with
        | zero => exact Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_apply a))
        | succ n' => exact continuous_const
  exact hgen Finset.univ k

/-- **Univariate Hurwitz Lemma for the Upper Half-Plane** (via projective compactness). -/
theorem hurwitz_poly_im_le_zero {d : ℕ} {f_seq : ℕ → Polynomial ℂ} {f : Polynomial ℂ}
    (hdeg_seq : ∀ n, (f_seq n).natDegree ≤ d) (_hdeg_f : f.natDegree ≤ d) (hf_ne : f ≠ 0)
    (htend : ∀ k, Tendsto (fun n => (f_seq n).coeff k) atTop (nhds (f.coeff k)))
    (hstab : ∀ n (w : ℂ), 0 < w.im → (f_seq n).eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0 := by
  let K : Set (ℝ × ℂ) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.im ≤ 0 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}
  have hK_compact : IsCompact K := by
    have hsub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := by
      rintro ⟨u, v⟩ ⟨hu0, hu1, _, hnorm⟩
      refine ⟨⟨hu0, hu1⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      nlinarith [norm_nonneg v]
    have hclosed : IsClosed K := by
      have h1 : IsClosed {p : ℝ × ℂ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℂ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
      have h3 : IsClosed {p : ℝ × ℂ | p.2.im ≤ 0} :=
        isClosed_le (Complex.continuous_im.comp continuous_snd) continuous_const
      have h4 : IsClosed {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 = 1} :=
        isClosed_eq ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2))
          continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset hclosed hsub)
  have hex_rep : ∀ n : ℕ, ∃ (c : ℂ) (x : Fin d → ℝ × ℂ),
      (∀ j, x j ∈ K) ∧ f_seq n = Polynomial.C c * projPoly x := by
    intro n
    by_cases h0 : f_seq n = 0
    · refine ⟨0, fun _ => (0, -1), fun _ => ?_, by simp [h0]⟩
      simp [K]
    · have hsplit := (IsAlgClosed.splits (f_seq n)).eq_prod_roots
      have hcard : (f_seq n).roots.card = (f_seq n).natDegree :=
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (f_seq n))).symm
      set L : List ℂ := (f_seq n).roots.toList
      have hL_len : L.length = (f_seq n).natDegree := by simp [L, hcard]
      have hL_mem : ∀ r ∈ L, r.im ≤ 0 := by
        intro r hr
        have hr' : r ∈ (f_seq n).roots := Multiset.mem_toList.mp hr
        by_contra hgt; push Not at hgt
        exact hstab n r hgt ((Polynomial.mem_roots h0).mp hr')
      let sfun : Fin d → ℝ := fun j =>
        if h : j.1 < L.length then Real.sqrt (1 + ‖L[j.1]‖ ^ 2) else 1
      let x : Fin d → ℝ × ℂ := fun j =>
        if h : j.1 < L.length then (1 / sfun j, L[j.1] / (sfun j : ℂ)) else (0, -1)
      let c : ℂ := (f_seq n).leadingCoeff * ∏ j : Fin d, (sfun j : ℂ)
      refine ⟨c, x, ?_, ?_⟩
      · intro j
        dsimp [x, sfun, K]
        split_ifs with h
        · have hs_pos : 0 < Real.sqrt (1 + ‖L[j.1]‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hs_ge1 : 1 ≤ Real.sqrt (1 + ‖L[j.1]‖ ^ 2) :=
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (1 + ‖L[j.1]‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖L[j.1]‖])
          have hs_sq : Real.sqrt (1 + ‖L[j.1]‖ ^ 2) ^ 2 = 1 + ‖L[j.1]‖ ^ 2 :=
            Real.sq_sqrt (by positivity)
          have him_le : (L[j.1]).im ≤ 0 := hL_mem L[j.1] (List.getElem_mem h)
          refine ⟨by positivity, (div_le_one hs_pos).mpr hs_ge1, ?_, ?_⟩
          · rw [Complex.div_ofReal_im]
            exact div_nonpos_of_nonpos_of_nonneg him_le (le_of_lt hs_pos)
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)]
            field_simp [ne_of_gt hs_pos]
            linarith
        · simp
      · have hprod_eq : ((f_seq n).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
            ∏ j : Fin d, Polynomial.C (sfun j : ℂ) *
              (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2) := by
          have hL_prod : ((f_seq n).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod =
              (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
            have : (L : Multiset ℂ) = (f_seq n).roots := Multiset.coe_toList _
            rw [← this]; rfl
          rw [hL_prod]
          have hfin_prod :
              ∏ j : Fin d, Polynomial.C (sfun j : ℂ) *
                (Polynomial.C ((x j).1 : ℂ) * Polynomial.X - Polynomial.C (x j).2) =
              ∏ j : Fin d, if h : j.1 < L.length then Polynomial.X - Polynomial.C L[j.1] else 1 := by
            apply Finset.prod_congr rfl; intro j _
            dsimp [x, sfun]
            split_ifs with h
            · have hs_ne : (Real.sqrt (1 + ‖L[j.1]‖ ^ 2) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
              rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
              have h1 : (Real.sqrt (1 + ‖L[j.1]‖ ^ 2) : ℂ) *
                  ((1 / Real.sqrt (1 + ‖L[j.1]‖ ^ 2) : ℝ) : ℂ) = 1 := by
                push_cast; field_simp [hs_ne]
              have h2 : (Real.sqrt (1 + ‖L[j.1]‖ ^ 2) : ℂ) *
                  (L[j.1] / (Real.sqrt (1 + ‖L[j.1]‖ ^ 2) : ℂ)) = L[j.1] := by
                field_simp [hs_ne]
              rw [h1, h2, map_one, one_mul]
            · simp
          rw [hfin_prod]
          have hlen_le : L.length ≤ d := by rw [hL_len]; exact hdeg_seq n
          have hlist_fin : (L.map (fun r => Polynomial.X - Polynomial.C r)).prod =
              ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.1]) := by
            rw [← List.prod_ofFn]
            congr 1
            apply List.ext_getElem
            · simp
            · intro i h1 h2; simp
          rw [hlist_fin]
          symm
          rw [← Finset.prod_filter_of_ne (p := fun j : Fin d => j.1 < L.length)]
          · refine Finset.prod_bij (fun j hj => ⟨j.1, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin L.length => x.1) h)
            · intro i _
              exact ⟨⟨i.1, lt_of_lt_of_le i.2 hlen_le⟩, by simp [i.2], Fin.ext rfl⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [hj]
          · intro j _ hne
            by_contra hnot; apply hne; simp [hnot]
        conv_lhs => rw [hsplit]
        rw [hprod_eq, Finset.prod_mul_distrib, ← map_prod]
        unfold projPoly
        dsimp [c]
        rw [map_mul, mul_assoc]
  choose c_seq x_seq hx_mem hf_eq using hex_rep
  have hKd_compact : IsCompact (Set.pi Set.univ (fun _ : Fin d => K)) :=
    isCompact_univ_pi (fun _ => hK_compact)
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hx_tend⟩ :=
    hKd_compact.tendsto_subseq (fun n j _ => hx_mem n j)
  have hPstar_ne : projPoly xstar ≠ 0 := by
    unfold projPoly
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hmem := hxstar_mem j (Set.mem_univ j)
    rcases hmem with ⟨hu0, _, _, hnorm⟩
    intro hfac0
    by_cases hu : (xstar j).1 = 0
    · have hv_norm : ‖(xstar j).2‖ = 1 := by
        have hsq : ‖(xstar j).2‖ ^ 2 = 1 := by rw [hu] at hnorm; linarith
        nlinarith [norm_nonneg (xstar j).2]
      have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) hfac0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero,
        zero_sub, Polynomial.coeff_zero, neg_eq_zero] at hc0
      rw [hc0, norm_zero] at hv_norm
      norm_num at hv_norm
    · have hc1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) hfac0
      simp at hc1
      exact hu hc1
  have hex_k0 : ∃ k0 : ℕ, (projPoly xstar).coeff k0 ≠ 0 := by
    by_contra hall; push Not at hall; apply hPstar_ne; ext k; exact hall k
  rcases hex_k0 with ⟨k0, hk0⟩
  have hP_tend : ∀ k : ℕ,
      Tendsto (fun n => (projPoly (x_seq (φ n))).coeff k) atTop (nhds ((projPoly xstar).coeff k)) :=
    fun k => ((continuous_projPoly_coeff k).tendsto xstar).comp hx_tend
  set cstar : ℂ := f.coeff k0 / (projPoly xstar).coeff k0
  have hc_tend : Tendsto (fun n => c_seq (φ n)) atTop (nhds cstar) := by
    have hf_sub : Tendsto (fun n => (f_seq (φ n)).coeff k0) atTop (nhds (f.coeff k0)) :=
      (htend k0).comp hφ_mono.tendsto_atTop
    have hdiv := hf_sub.div (hP_tend k0) hk0
    have hev : (fun n => (f_seq (φ n)).coeff k0 / (projPoly (x_seq (φ n))).coeff k0) =ᶠ[atTop]
        (fun n => c_seq (φ n)) := by
      have hne_ev : ∀ᶠ n in atTop, (projPoly (x_seq (φ n))).coeff k0 ≠ 0 :=
        (hP_tend k0).eventually_ne hk0
      filter_upwards [hne_ev] with n hn
      rw [hf_eq (φ n), Polynomial.coeff_C_mul, mul_div_cancel_right₀ _ hn]
    exact hdiv.congr' hev
  have hf_star : f = Polynomial.C cstar * projPoly xstar := by
    ext k
    rw [Polynomial.coeff_C_mul]
    have h1 : Tendsto (fun n => (f_seq (φ n)).coeff k) atTop (nhds (f.coeff k)) :=
      (htend k).comp hφ_mono.tendsto_atTop
    have h2 : Tendsto (fun n => c_seq (φ n) * (projPoly (x_seq (φ n))).coeff k) atTop
        (nhds (cstar * (projPoly xstar).coeff k)) := hc_tend.mul (hP_tend k)
    have heq_fn : (fun n => (f_seq (φ n)).coeff k) =
        (fun n => c_seq (φ n) * (projPoly (x_seq (φ n))).coeff k) := by
      ext n; rw [hf_eq (φ n), Polynomial.coeff_C_mul]
    rw [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  have hcstar_ne : cstar ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hf_star; exact hf_ne hf_star
  intro w hw
  rw [hf_star, Polynomial.eval_mul, Polynomial.eval_C]
  apply mul_ne_zero hcstar_ne
  unfold projPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  have hmem := hxstar_mem j (Set.mem_univ j)
  rcases hmem with ⟨hu0, _, hvim, hnorm⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  by_cases hu : (xstar j).1 = 0
  · rw [hu, Complex.ofReal_zero, zero_mul, zero_sub, neg_ne_zero]
    intro hv0; rw [hu, hv0] at hnorm; simp at hnorm
  · have hu_pos : 0 < (xstar j).1 := lt_of_le_of_ne hu0 (Ne.symm hu)
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have : 0 < (xstar j).1 * w.im := mul_pos hu_pos hw
    linarith

/-! ### 2. Gurvits' 1-Variable Capacity Lemma -/

private lemma gurvits_const_anti {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) := by
    intro k hk
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero => norm_num
      | succ s =>
        set n : ℕ := s + 2
        have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hcast1 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
        have hcast2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast1, hcast2]
        have hbern : (1 : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤
            (1 - 1 / (n : ℝ) ^ 2) ^ (n - 1) := by
          have hge : (-2 : ℝ) ≤ -(1 / (n : ℝ) ^ 2) := by
            have : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith
            linarith
          have hb := one_add_mul_le_pow hge (n - 1)
          have hsub : 1 + -(1 / (n : ℝ) ^ 2) = 1 - 1 / (n : ℝ) ^ 2 := by ring
          have hmul : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) * -(1 / (n : ℝ) ^ 2) =
              1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 := by ring
          rw [hsub, hmul] at hb
          exact hb
        have hprod_ge : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) * (1 - 1 / (n : ℝ) ^ 2) ^ (n - 1) := by
          have hlin : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) * (1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) := by
            rw [hcast1]
            have hsimp : ((n : ℝ) + 1) / (n : ℝ) * (1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) =
                ((n : ℝ) ^ 3 + 1) / (n : ℝ) ^ 3 := by
              field_simp [ne_of_gt hn_pos]; ring
            rw [hsimp, one_le_div (by positivity)]
            linarith
          exact le_trans hlin (mul_le_mul_of_nonneg_left hbern (by positivity))
        have hbase_eq : (1 - 1 / (n : ℝ) ^ 2) = (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 1) / (n : ℝ)) := by
          field_simp [ne_of_gt hn_pos]; ring
        rw [hbase_eq, mul_pow] at hprod_ge
        have hpow_comb : ((n : ℝ) + 1) / (n : ℝ) *
            ((((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ)) ^ (n - 1)) =
            (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ)) ^ n := by
          have hn_eq : (n - 1) + 1 = n := by omega
          calc ((n : ℝ) + 1) / (n : ℝ) *
                ((((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ)) ^ (n - 1))
              = (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) *
                ((((n : ℝ) + 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ))) := by ring
            _ = (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ)) ^ ((n - 1) + 1) := by
                rw [pow_succ]
            _ = (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (((n : ℝ) + 1) / (n : ℝ)) ^ n := by
                rw [hn_eq]
        rw [hpow_comb] at hprod_ge
        have hmul_pos : 0 < ((n : ℝ) / ((n : ℝ) + 1)) ^ n := by positivity
        have hcancel : (((n : ℝ) + 1) / (n : ℝ)) ^ n * ((n : ℝ) / ((n : ℝ) + 1)) ^ n = 1 := by
          rw [← mul_pow]
          have : ((n : ℝ) + 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
          rw [this, one_pow]
        have hres := mul_le_mul_of_nonneg_right hprod_ge (le_of_lt hmul_pos)
        rw [one_mul, mul_assoc, hcancel, mul_one] at hres
        exact hres
  have hind : ∀ t : ℕ,
      (((m + t - 1 : ℕ) : ℝ) / ((m + t : ℕ) : ℝ)) ^ (m + t - 1) ≤
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ r ihr =>
      have h1 : m + (r + 1) - 1 = m + r := by omega
      have h2 : m + (r + 1) = (m + r) + 1 := by omega
      rw [h1, h2]
      exact le_trans (hstep (m + r) (by omega)) ihr
  have hd_eq : m + (d - m) = d := by omega
  simpa [hd_eq] using hind (d - m)

/-- **Gurvits' 1-Variable Capacity Lemma**. -/
theorem gurvits_univariate_lemma {d : ℕ} (hd : 1 ≤ d) {g : Polynomial ℝ}
    (hdeg : g.natDegree ≤ d) (hnn : ∀ k, 0 ≤ g.coeff k)
    (hstab : ∀ w : ℂ, 0 < w.im → (g.map (algebraMap ℝ ℂ)).eval w ≠ 0)
    {C : ℝ} (hC : ∀ t : ℝ, 0 < t → C ≤ g.eval t / t) :
    (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) * C ≤ g.coeff 1 := by
  have hc_le1 : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by exact_mod_cast (show 0 < d by omega))]
    exact_mod_cast Nat.sub_le d 1
  have hc_nn : 0 ≤ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) := by positivity
  by_cases hC0 : C ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc_nn hC0) (hnn 1)
  push Not at hC0
  -- Case 1: g.natDegree = 0
  by_cases hdeg0 : g.natDegree = 0
  · exfalso
    have hconst : ∀ t : ℝ, g.eval t = g.coeff 0 := fun t => by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.eval_C
    have ha_nn : 0 ≤ g.coeff 0 := hnn 0
    let t : ℝ := (g.coeff 0 + 1) / C
    have ht_pos : 0 < t := by positivity
    have h1 := hC t ht_pos
    rw [hconst t] at h1
    have h2 : g.coeff 0 / t < C := by
      dsimp [t]
      rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  -- Case 2: g.coeff 0 = 0
  by_cases hg0 : g.coeff 0 = 0
  · have hC_le : C ≤ g.coeff 1 := by
      have hdiv_eq : ∀ t : ℝ, 0 < t →
          g.eval t / t = g.coeff 1 + ∑ k ∈ Finset.range (g.natDegree - 1),
            g.coeff (k + 2) * t ^ (k + 1) := by
        intro t ht
        rw [Polynomial.eval_eq_sum_range]
        have hm1 : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hdeg0
        have hrange : g.natDegree + 1 = (g.natDegree - 1) + 2 := by omega
        rw [hrange, Finset.sum_range_succ', hg0, pow_zero, mul_one, add_zero,
          Finset.sum_range_succ', pow_one, add_div, mul_div_cancel_right₀ _ (ne_of_gt ht),
          Finset.sum_div, add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro k _
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt ht)]
      have hcont : Continuous (fun t : ℝ => g.coeff 1 + ∑ k ∈ Finset.range (g.natDegree - 1),
          g.coeff (k + 2) * t ^ (k + 1)) :=
        continuous_const.add (vdw_continuous_sum (s := Finset.range (g.natDegree - 1)) fun k _ =>
          continuous_const.mul (continuous_id.pow (k + 1)))
      have hval0 : g.coeff 1 + ∑ k ∈ Finset.range (g.natDegree - 1),
          g.coeff (k + 2) * (0 : ℝ) ^ (k + 1) = g.coeff 1 := by simp
      have htend : Tendsto (fun t : ℝ => g.coeff 1 + ∑ k ∈ Finset.range (g.natDegree - 1),
          g.coeff (k + 2) * t ^ (k + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g.coeff 1)) := by
        simpa only [hval0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hle_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          C ≤ g.coeff 1 + ∑ k ∈ Finset.range (g.natDegree - 1), g.coeff (k + 2) * t ^ (k + 1) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← hdiv_eq t ht]
        exact hC t ht
      exact ge_of_tendsto htend hle_ev
    calc (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) * C
        ≤ 1 * C := mul_le_mul_of_nonneg_right hc_le1 (le_of_lt hC0)
      _ = C := one_mul C
      _ ≤ g.coeff 1 := hC_le
  -- Case 3: g.coeff 0 > 0 and m := g.natDegree ≥ 1
  set m : ℕ := g.natDegree
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hdeg0
  have hg0_pos : 0 < g.coeff 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hg0)
  have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hg0_pos
  by_cases hm_eq1 : m = 1
  · have hg_lin : ∀ t : ℝ, g.eval t = g.coeff 0 + g.coeff 1 * t := fun t => by
      rw [Polynomial.eval_eq_sum_range, show g.natDegree = 1 from hm_eq1]
      simp [Finset.sum_range_succ]
    have hC_le : C ≤ g.coeff 1 := by
      by_contra hlt; push Not at hlt
      let t : ℝ := (g.coeff 0 + 1) / (C - g.coeff 1)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have h1 := hC t ht_pos
      rw [hg_lin t, add_div, mul_div_cancel_right₀ _ (ne_of_gt ht_pos)] at h1
      have h2 : g.coeff 0 / t < C - g.coeff 1 := by
        dsimp [t]
        rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    calc (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) * C
        ≤ 1 * C := mul_le_mul_of_nonneg_right hc_le1 (le_of_lt hC0)
      _ = C := one_mul C
      _ ≤ g.coeff 1 := hC_le
  have hm2 : 2 ≤ m := by omega
  set gC : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  have hgC_ne : gC ≠ 0 := by
    intro h0; apply hg_ne
    exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [gC] using h0)
  have hsplit := (IsAlgClosed.splits gC).eq_prod_roots
  have hdeg_gC : gC.natDegree = m := Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective g
  have hroots_card : gC.roots.card = m := by
    rw [← hdeg_gC]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits gC)).symm
  have hroot_real_neg : ∀ r ∈ gC.roots, r.im = 0 ∧ r.re < 0 := by
    intro r hr
    have hzero : gC.eval r = 0 := (Polynomial.mem_roots hgC_ne).mp hr
    have him_le : r.im ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hstab r hgt hzero
    have hconj_zero : gC.eval (starRingEnd ℂ r) = 0 := by
      have h1 : gC.eval (starRingEnd ℂ r) = starRingEnd ℂ (gC.eval r) := by
        dsimp [gC]
        rw [Polynomial.eval_map, Polynomial.eval_map,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        apply Finset.sum_congr rfl; intro k _
        simp
      rw [h1, hzero, map_zero]
    have him_ge : 0 ≤ r.im := by
      by_contra hlt; push Not at hlt
      exact hstab (starRingEnd ℂ r) (by simp [hlt]) hconj_zero
    have him0 : r.im = 0 := le_antisymm him_le him_ge
    have hr_real : r = (r.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hreal_zero : g.eval r.re = 0 := by
      have h1 : gC.eval (r.re : ℂ) = ((g.eval r.re : ℝ) : ℂ) := by
        dsimp [gC]; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
        push_cast; rfl
      rw [← hr_real, hzero] at h1
      exact Complex.ofReal_injective h1.symm
    have hre_neg : r.re < 0 := by
      by_contra hge; push Not at hge
      have hge_g0 : g.coeff 0 ≤ g.eval r.re := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
        have hrest : 0 ≤ ∑ k ∈ Finset.range g.natDegree, g.coeff (k + 1) * r.re ^ (k + 1) :=
          Finset.sum_nonneg (fun k _ => mul_nonneg (hnn (k + 1)) (pow_nonneg hge _))
        simp only [pow_zero, mul_one]; linarith
      linarith
    exact ⟨him0, hre_neg⟩
  set L : List ℂ := gC.roots.toList
  have hL_len : L.length = m := by simp [L, hroots_card]
  let α : Fin m → ℝ := fun j => -(L[j.1]'(by omega)).re⁻¹
  have hα_pos : ∀ j : Fin m, 0 < α j := by
    intro j
    have hmem : L[j.1]'(by omega) ∈ gC.roots := Multiset.mem_toList.mp (List.getElem_mem _)
    dsimp [α]; rw [neg_pos, inv_lt_zero]; exact (hroot_real_neg _ hmem).2
  have hg_fact : ∀ t : ℝ, g.eval t = g.coeff 0 * ∏ j : Fin m, (1 + α j * t) := by
    intro t
    have hC_eval : ∀ x : ℝ, gC.eval (x : ℂ) =
        gC.leadingCoeff * ∏ j : Fin m, ((x : ℂ) - ((L[j.1]'(by omega)).re : ℂ)) := by
      intro x
      conv_lhs => rw [hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
      congr 1
      have hcoe : (L : Multiset ℂ) = gC.roots := Multiset.coe_toList _
      rw [← hcoe]
      change ((L.map (fun r => Polynomial.X - Polynomial.C r)).map (Polynomial.eval (x : ℂ))).prod = _
      rw [List.map_map, ← List.prod_ofFn]
      have heq_list : (L.map (Polynomial.eval (x : ℂ) ∘ fun r => Polynomial.X - Polynomial.C r)) =
          List.ofFn (fun j : Fin m => (x : ℂ) - ((L[j.1]'(by omega)).re : ℂ)) := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro i h1 h2
          simp only [List.getElem_map, Function.comp_apply, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, List.getElem_ofFn]
          have hmem : L[i]'(by simp at h2; omega) ∈ gC.roots :=
            Multiset.mem_toList.mp (List.getElem_mem _)
          congr 1; exact Complex.ext rfl (by simp [(hroot_real_neg _ hmem).1])
      rw [heq_list]
    have hC_eq_R : ∀ x : ℝ, gC.eval (x : ℂ) = ((g.eval x : ℝ) : ℂ) := fun x => by
      dsimp [gC]; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast; rfl
    have h0_eval := hC_eval 0
    have ht_eval := hC_eval t
    rw [hC_eq_R 0, ← Polynomial.coeff_zero_eq_eval_zero] at h0_eval
    rw [hC_eq_R t] at ht_eval
    have hprod_id : (∏ j : Fin m, (((0 : ℝ) : ℂ) - ((L[j.1]'(by omega)).re : ℂ))) *
        (∏ j : Fin m, ((1 + α j * t : ℝ) : ℂ)) =
        ∏ j : Fin m, ((t : ℂ) - ((L[j.1]'(by omega)).re : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      have hmem : L[j.1]'(by omega) ∈ gC.roots := Multiset.mem_toList.mp (List.getElem_mem _)
      have hne : ((L[j.1]'(by omega)).re : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_lt (hroot_real_neg _ hmem).2)
      dsimp [α]; push_cast; field_simp [hne]; ring
    apply Complex.ofReal_injective
    calc ((g.eval t : ℝ) : ℂ)
        = gC.leadingCoeff * ∏ j : Fin m, ((t : ℂ) - ((L[j.1]'(by omega)).re : ℂ)) := ht_eval
      _ = gC.leadingCoeff * ((∏ j : Fin m, (((0 : ℝ) : ℂ) - ((L[j.1]'(by omega)).re : ℂ))) *
            (∏ j : Fin m, ((1 + α j * t : ℝ) : ℂ))) := by rw [← hprod_id]
      _ = (gC.leadingCoeff * ∏ j : Fin m, (((0 : ℝ) : ℂ) - ((L[j.1]'(by omega)).re : ℂ))) *
            (∏ j : Fin m, ((1 + α j * t : ℝ) : ℂ)) := by ring
      _ = ((g.coeff 0 : ℝ) : ℂ) * (∏ j : Fin m, ((1 + α j * t : ℝ) : ℂ)) := by rw [← h0_eval]
      _ = ((g.coeff 0 * ∏ j : Fin m, (1 + α j * t) : ℝ) : ℂ) := by push_cast; rfl
  set S : ℝ := ∑ j : Fin m, α j
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ => hα_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hg1_eq : g.coeff 1 = g.coeff 0 * S := by
    have hpoly_eq : g = Polynomial.C (g.coeff 0) *
        ∏ j : Fin m, (1 + Polynomial.C (α j) * Polynomial.X) := by
      apply Polynomial.funext; intro t
      rw [hg_fact t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1; apply Finset.prod_congr rfl; intro j _; simp
    have hderiv_prod : ∀ (s : Finset (Fin m)),
        (∏ j ∈ s, (1 + Polynomial.C (α j) * Polynomial.X)).derivative.eval 0 =
        ∑ j ∈ s, α j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.derivative_add,
          Polynomial.derivative_one, zero_add, Polynomial.derivative_C_mul_X,
          Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, one_mul,
          Polynomial.eval_prod, Finset.sum_insert ha, ih]
        have h1 : ∏ j ∈ t, (1 + Polynomial.C (α j) * Polynomial.X).eval 0 = 1 :=
          Finset.prod_eq_one (fun j _ => by simp)
        rw [h1, mul_one]
    have hc1 : g.coeff 1 = g.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hc1]
    conv_lhs => rw [hpoly_eq]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, hderiv_prod Finset.univ]
  let tstar : ℝ := (m : ℝ) / (((m - 1 : ℕ) : ℝ) * S)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmp1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have htstar_pos : 0 < tstar := by positivity
  have hamgm : ∏ j : Fin m, (1 + α j * tstar) ≤ (1 + (S / (m : ℝ)) * tstar) ^ m := by
    have hfac_nn : ∀ j : Fin m, 0 ≤ 1 + α j * tstar := fun j => by
      have := hα_pos j; positivity
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin m => (1 : ℝ) / (m : ℝ)) (fun j => 1 + α j * tstar)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hm_pos])
      (fun j _ => hfac_nn j)
    have hlhs : ∏ j : Fin m, (1 + α j * tstar) ^ ((1 : ℝ) / (m : ℝ)) =
        (∏ j : Fin m, (1 + α j * tstar)) ^ ((1 : ℝ) / (m : ℝ)) :=
      (vdw_rpow_finset_prod Finset.univ _ (fun j _ => hfac_nn j) _).symm
    have hrhs : ∑ j : Fin m, (1 : ℝ) / (m : ℝ) * (1 + α j * tstar) = 1 + (S / (m : ℝ)) * tstar := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      dsimp [S]; field_simp [ne_of_gt hm_pos]
    rw [hlhs, hrhs] at h1
    have hprod_nn : 0 ≤ ∏ j : Fin m, (1 + α j * tstar) :=
      Finset.prod_nonneg (fun j _ => hfac_nn j)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) h1 (le_of_lt hm_pos)
    rw [← Real.rpow_mul hprod_nn, one_div_mul_cancel (ne_of_gt hm_pos),
      Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hval_base : 1 + (S / (m : ℝ)) * tstar = (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    dsimp [tstar]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm1
    field_simp [ne_of_gt hm_pos, ne_of_gt hmp1_pos, ne_of_gt hS_pos]
    rw [hsub]; ring
  have hC_tstar := hC tstar htstar_pos
  rw [hg_fact tstar] at hC_tstar
  have hC_ub : C ≤ g.coeff 1 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := by
    have h1 : C ≤ g.coeff 0 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ m / tstar :=
      le_trans hC_tstar (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by rwa [hval_base] at hamgm) (le_of_lt hg0_pos))
        (le_of_lt htstar_pos))
    have hpow_m : ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ m =
        ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      have hm_succ : (m - 1) + 1 = m := by omega
      rw [← pow_succ, hm_succ]
    have hsimp : g.coeff 0 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ m / tstar =
        g.coeff 1 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) := by
      rw [hpow_m, hg1_eq]
      dsimp [tstar]
      field_simp [ne_of_gt hm_pos, ne_of_gt hmp1_pos, ne_of_gt hS_pos]
    rwa [hsimp] at h1
  have hm_bound : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * C ≤ g.coeff 1 := by
    have hpos : 0 < (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hC_ub (le_of_lt hpos)
    have hcancel : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) *
        (g.coeff 1 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)) = g.coeff 1 := by
      have : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) = 1 := by
        rw [← mul_pow]
        have : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 := by
          field_simp [ne_of_gt hm_pos, ne_of_gt hmp1_pos]
        rw [this, one_pow]
      calc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) *
            (g.coeff 1 * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1))
          = g.coeff 1 * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) *
            ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)) := by ring
        _ = g.coeff 1 := by rw [this, mul_one]
    rwa [hcancel] at hmul
  exact le_trans (mul_le_mul_of_nonneg_right (gurvits_const_anti hm1 hdeg) (le_of_lt hC0)) hm_bound

/-! ### 3. Real-Stable Multivariate Polynomials & Gurvits' Induction -/

def IsRealStable {k : ℕ} (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ z : Fin k → ℂ, (∀ j, 0 < (z j).im) → MvPolynomial.aeval z p ≠ 0

def NonnegCoeffs {k : ℕ} (p : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ d : Fin k →₀ ℕ, 0 ≤ p.coeff d

noncomputable def polyCap {k : ℕ} (p : MvPolynomial (Fin k) ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}

/-- The ring homomorphism setting the last variable to `0`. -/
private noncomputable def evalLastZeroHom (k : ℕ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* MvPolynomial (Fin k) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℝ) (fun i : Fin k => MvPolynomial.X i) 0)

/-- The operator `(∂_{x_k} p)|_{x_k = 0}`. -/
noncomputable def dropLastDeriv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) : MvPolynomial (Fin k) ℝ :=
  evalLastZeroHom k (MvPolynomial.pderiv (Fin.last k) p)

/-- Univariate complex slice `w ↦ p(z_0, …, z_{k-1}, w)` as a `RingHom`. -/
private noncomputable def complexSliceHom {k : ℕ} (z : Fin k → ℂ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (Fin.snoc (α := fun _ => Polynomial ℂ) (fun i : Fin k => Polynomial.C (z i)) Polynomial.X)

/-- Univariate real slice `t ↦ p(x_0, …, x_{k-1}, t)` as a `RingHom`. -/
private noncomputable def realSliceHom {k : ℕ} (x : Fin k → ℝ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.snoc (α := fun _ => Polynomial ℝ) (fun i : Fin k => Polynomial.C (x i)) Polynomial.X)

/-- Univariate complex line slice `t ↦ p(z0 + t • 1)` as a `RingHom`. -/
private noncomputable def lineSliceHom {k : ℕ} (z0 : Fin k → ℂ) :
    MvPolynomial (Fin k) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun i => Polynomial.C (z0 i) + Polynomial.X)

private lemma eval_complexSlice {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (z : Fin k → ℂ) (w : ℂ) :
    (complexSliceHom z p).eval w = MvPolynomial.aeval (Fin.snoc (α := fun _ => ℂ) z w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [complexSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hq]
    refine congrArg (_ * ·) ?_
    simp only [complexSliceHom, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma eval_realSlice {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (x : Fin k → ℝ) (t : ℝ) :
    (realSliceHom x p).eval t = MvPolynomial.eval (Fin.snoc (α := fun _ => ℝ) x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hq]
    refine congrArg (_ * ·) ?_
    simp only [realSliceHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma map_realSlice {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) :
    (realSliceHom x p).map (algebraMap ℝ ℂ) = complexSliceHom (fun i => (x i : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realSliceHom, complexSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.map_mul, map_mul, hq]
    refine congrArg (_ * ·) ?_
    simp only [realSliceHom, complexSliceHom, MvPolynomial.eval₂Hom_X']
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma derivative_complexSlice {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (z : Fin k → ℂ) :
    (complexSliceHom z p).derivative = complexSliceHom z (MvPolynomial.pderiv (Fin.last k) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [complexSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.derivative_mul, hq, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    simp only [complexSliceHom, MvPolynomial.eval₂Hom_X']
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Polynomial.derivative_X, mul_one, MvPolynomial.pderiv_X_self,
        map_one, mul_one]; ring
    · intro j
      have hne : Fin.castSucc j ≠ Fin.last k := Fin.castSucc_ne_last j
      simp only [Fin.snoc_castSucc, Polynomial.derivative_C, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero]
      ring

private lemma derivative_realSlice {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) :
    (realSliceHom x p).derivative = realSliceHom x (MvPolynomial.pderiv (Fin.last k) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.derivative_mul, hq, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    simp only [realSliceHom, MvPolynomial.eval₂Hom_X']
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Polynomial.derivative_X, mul_one, MvPolynomial.pderiv_X_self,
        map_one, mul_one]; ring
    · intro j
      have hne : Fin.castSucc j ≠ Fin.last k := Fin.castSucc_ne_last j
      simp only [Fin.snoc_castSucc, Polynomial.derivative_C, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero]
      ring

private lemma eval_evalLastZero {k : ℕ} (q : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) :
    MvPolynomial.eval x (evalLastZeroHom k q) = MvPolynomial.eval (Fin.snoc (α := fun _ => ℝ) x 0) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [evalLastZeroHom]
  | add r s hr hs => simp [hr, hs]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, hr]
    congr 1
    simp only [evalLastZeroHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma eval_dropLastDeriv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) :
    MvPolynomial.eval x (dropLastDeriv p) = (realSliceHom x p).coeff 1 := by
  have hc1 : (realSliceHom x p).coeff 1 = (realSliceHom x p).derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [hc1, derivative_realSlice, eval_realSlice]
  exact eval_evalLastZero (MvPolynomial.pderiv (Fin.last k) p) x

private lemma coeff_dropLastDeriv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (d : Fin k →₀ ℕ) :
    (dropLastDeriv p).coeff d =
      p.coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1) := by
  have hsingle : ∀ (e : Fin (k + 1) →₀ ℕ) (a : ℝ),
      (dropLastDeriv (MvPolynomial.monomial e a)).coeff d =
      (MvPolynomial.monomial e a).coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1) := by
    intro e a
    unfold dropLastDeriv evalLastZeroHom
    rw [MvPolynomial.pderiv_monomial]
    by_cases he : e (Fin.last k) = 1
    · simp only [he, Nat.cast_one, mul_one]
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      set e' : Fin (k + 1) →₀ ℕ := e - Finsupp.single (Fin.last k) 1
      have he'_last : e' (Fin.last k) = 0 := by
        simp [e', he]
      have hprod : (e'.prod fun i n =>
            (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℝ) (fun j => MvPolynomial.X j) 0 i) ^ n) =
          MvPolynomial.monomial (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) 1 := by
        rw [vdw_prod_snoc, he'_last, pow_zero, one_mul, MvPolynomial.monomial_eq, map_one, one_mul]
        have hcom : Finsupp.comapDomain Fin.castSucc e' (Fin.castSucc_injective k).injOn =
            Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn := by
          ext j
          simp [e', Finsupp.comapDomain_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
        rw [hcom]
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      have hiff : Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn = d ↔
          e = d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1 := by
        constructor
        · intro h; ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [he, vdw_mapDomain_last_eq_zero]
          · intro j
            have hj := DFunLike.congr_fun h j
            simp only [Finsupp.comapDomain_apply] at hj
            simp [hj, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
              vdw_mapDomain_castSucc_apply]
        · intro h; ext j
          have hj := DFunLike.congr_fun h (Fin.castSucc j)
          simp only [Finsupp.add_apply, vdw_mapDomain_castSucc_apply,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero] at hj
          simpa [Finsupp.comapDomain_apply] using hj
      by_cases hcond : Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn = d
      · rw [if_pos hcond, if_pos (hiff.mp hcond)]
      · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]
    · have hrhs : (MvPolynomial.monomial e a).coeff
          (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1) = 0 := by
        rw [MvPolynomial.coeff_monomial]
        have hne : e ≠ d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1 := by
          intro h
          have hlast := DFunLike.congr_fun h (Fin.last k)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, vdw_mapDomain_last_eq_zero,
            zero_add] at hlast
          exact he hlast
        simp [hne]
      rw [hrhs]
      by_cases he0 : e (Fin.last k) = 0
      · simp [he0]
      · set e' : Fin (k + 1) →₀ ℕ := e - Finsupp.single (Fin.last k) 1
        have hpos : 0 < e' (Fin.last k) := by
          simp only [e', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, vdw_prod_snoc,
          zero_pow (Nat.ne_of_gt hpos), zero_mul, mul_zero]
        rfl
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  have hlin : dropLastDeriv (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) =
      ∑ e ∈ p.support, dropLastDeriv (MvPolynomial.monomial e (p.coeff e)) := by
    unfold dropLastDeriv; rw [map_sum, map_sum]
  rw [hlin, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl (fun e _ => hsingle e (p.coeff e))

private lemma nonnegCoeffs_dropLastDeriv {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hp : NonnegCoeffs p) : NonnegCoeffs (dropLastDeriv p) := fun d => by
  rw [coeff_dropLastDeriv]; exact hp _

private lemma isHomogeneous_dropLastDeriv {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous (k + 1)) : (dropLastDeriv p).IsHomogeneous k := by
  intro d hd
  rw [coeff_dropLastDeriv] at hd
  have hdeg := vdw_isHomogeneous_sum_eq hhom (MvPolynomial.mem_support_iff.mpr hd)
  have hsum : (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) 1).sum (fun _ n => n) =
      d.sum (fun _ n => n) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  rw [vdw_weight_one_eq_sum]
  omega

private lemma aeval_smul_homogeneous {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hhom : p.IsHomogeneous d) (c : ℂ) (z : Fin k → ℂ) :
    MvPolynomial.aeval (fun i => c * z i) p = c ^ d * MvPolynomial.aeval z p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.aeval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  have hdeg : e.sum (fun _ n => n) = d := vdw_isHomogeneous_sum_eq hhom he
  rw [Finsupp.prod_congr (g2 := fun i n => c ^ n * (z i) ^ n) (fun i _ => mul_pow c (z i) (e i)),
    Finsupp.prod_mul]
  have hpow : (e.prod fun _ n => c ^ n) = c ^ d := by
    unfold Finsupp.prod; rw [Finset.prod_pow_eq_pow_sum]; exact congrArg (c ^ ·) hdeg
  rw [hpow]; ring

private lemma realSlice_coeff_nonneg {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hnn : NonnegCoeffs p) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (m : ℕ) :
    0 ≤ (realSliceHom x p).coeff m := by
  have hsingle : ∀ (e : Fin (k + 1) →₀ ℕ) (a : ℝ), 0 ≤ a →
      0 ≤ (realSliceHom x (MvPolynomial.monomial e a)).coeff m := by
    intro e a ha
    rw [realSliceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, vdw_prod_snoc]
    have hprod : ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
          fun j n => (Polynomial.C (x j)) ^ n) =
        Polynomial.C ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
          fun j n => x j ^ n) := by
      unfold Finsupp.prod; rw [map_prod]
      apply Finset.prod_congr rfl; intro j _; rw [map_pow]
    rw [hprod]
    have hrew : Polynomial.C a * (Polynomial.X ^ e (Fin.last k) *
          Polynomial.C ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j n => x j ^ n)) =
        Polynomial.C (a * (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j n => x j ^ n) * Polynomial.X ^ e (Fin.last k) := by
      rw [map_mul]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact mul_nonneg ha (vdw_finsupp_prod_nonneg (fun j _ => pow_nonneg (hx j) _))
    · exact le_rfl
  conv_rhs => rw [p.as_sum]
  rw [map_sum, vdw_poly_sum_coeff]
  exact Finset.sum_nonneg (fun e _ => hsingle e (p.coeff e) (hnn e))

private lemma realSlice_natDegree_le {k d : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous d) (x : Fin k → ℝ) :
    (realSliceHom x p).natDegree ≤ d := by
  have hsingle : ∀ (e : Fin (k + 1) →₀ ℕ) (a : ℝ),
      e.sum (fun _ n => n) = d → (realSliceHom x (MvPolynomial.monomial e a)).natDegree ≤ d := by
    intro e a he
    rw [realSliceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, vdw_prod_snoc]
    have hprod : ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
          fun j n => (Polynomial.C (x j)) ^ n) =
        Polynomial.C ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
          fun j n => x j ^ n) := by
      unfold Finsupp.prod; rw [map_prod]
      apply Finset.prod_congr rfl; intro j _; rw [map_pow]
    rw [hprod]
    have hrew : Polynomial.C a * (Polynomial.X ^ e (Fin.last k) *
          Polynomial.C ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j n => x j ^ n)) =
        Polynomial.C (a * (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j n => x j ^ n) * Polynomial.X ^ e (Fin.last k) := by
      rw [map_mul]; ring
    rw [hrew]
    have hle : e (Fin.last k) ≤ d := by
      rw [← he]
      by_cases hm : Fin.last k ∈ e.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      · simp [Finsupp.notMem_support_iff.mp hm]
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hle
  rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact hsingle e (p.coeff e) (vdw_isHomogeneous_sum_eq hhom he)

private lemma realSlice_no_root_upperHalf {k d : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous d) (hstab : IsRealStable p) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i) :
    ∀ w : ℂ, 0 < w.im → ((realSliceHom x p).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
  intro w hw
  rw [map_realSlice, eval_complexSlice]
  set ε : ℝ := w.im / (2 * (|w.re| + 1))
  have hε_pos : 0 < ε := div_pos hw (by positivity)
  let lam : ℂ := ⟨1, ε⟩
  let v : Fin (k + 1) → ℂ := Fin.snoc (α := fun _ => ℂ) (fun i => (x i : ℂ)) w
  have hall_im : ∀ j : Fin (k + 1), 0 < (lam * v j).im := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [v, Fin.snoc_last, Complex.mul_im, lam, one_mul]
      have h1 : ε * |w.re| ≤ w.im / 2 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg w.re]
      have h2 : -|w.re| ≤ w.re := neg_abs_le w.re
      nlinarith
    · intro i
      simp only [v, Fin.snoc_castSucc, Complex.mul_im, lam, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_add]
      exact mul_pos hε_pos (hx i)
  have hnz := hstab (fun j => lam * v j) hall_im
  rw [aeval_smul_homogeneous hhom] at hnz
  exact right_ne_zero_of_mul hnz

private lemma eval_lineSlice {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (z0 : Fin k → ℂ) (t : ℂ) :
    (lineSliceHom z0 p).eval t = MvPolynomial.aeval (fun i => z0 i + t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineSliceHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hq]
    refine congrArg (_ * ·) ?_
    simp [lineSliceHom]

private lemma lineSlice_natDegree_le {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hhom : p.IsHomogeneous d) (z0 : Fin k → ℂ) :
    (lineSliceHom z0 p).natDegree ≤ d := by
  have hsingle : ∀ (e : Fin k →₀ ℕ) (a : ℝ), e.sum (fun _ n => n) = d →
      (lineSliceHom z0 (MvPolynomial.monomial e a)).natDegree ≤ d := by
    intro e a he
    rw [lineSliceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    have hcoe : (Polynomial.C.comp (algebraMap ℝ ℂ)) a = Polynomial.C (a : ℂ) := rfl
    rw [hcoe]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    unfold Finsupp.prod
    calc (∏ i ∈ e.support, (Polynomial.C (z0 i) + Polynomial.X) ^ e i).natDegree
        ≤ ∑ i ∈ e.support, ((Polynomial.C (z0 i) + Polynomial.X) ^ e i).natDegree :=
          Polynomial.natDegree_prod_le e.support (fun i => (Polynomial.C (z0 i) + Polynomial.X) ^ e i)
      _ ≤ ∑ i ∈ e.support, e i * (Polynomial.C (z0 i) + Polynomial.X).natDegree :=
          Finset.sum_le_sum
            (f := fun i => ((Polynomial.C (z0 i) + Polynomial.X) ^ e i).natDegree)
            (fun i _ => Polynomial.natDegree_pow_le)
      _ ≤ ∑ i ∈ e.support, e i * 1 := by
          apply Finset.sum_le_sum; intro i _
          apply Nat.mul_le_mul_left
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (by simp [Polynomial.natDegree_C]) (by simp [Polynomial.natDegree_X]))
      _ = d := by simp [← he, Finsupp.sum]
  rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact hsingle e (p.coeff e) (vdw_isHomogeneous_sum_eq hhom he)

private lemma lineSlice_ne_zero_of_nonneg {k d : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hhom : p.IsHomogeneous d) (hnn : NonnegCoeffs p) (hp_ne : p ≠ 0) (z0 : Fin k → ℂ) :
    lineSliceHom z0 p ≠ 0 := by
  intro h0
  have heval1_pos : 0 < MvPolynomial.eval (fun _ : Fin k => (1 : ℝ)) p := by
    rw [MvPolynomial.eval_eq']
    have hne : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty; apply hp_ne; rw [p.as_sum, hempty, Finset.sum_empty]
    obtain ⟨e0, he0⟩ := hne
    have hpos : 0 < p.coeff e0 :=
      lt_of_le_of_ne (hnn e0) (Ne.symm (MvPolynomial.mem_support_iff.mp he0))
    have hterm : p.coeff e0 * ∏ i : Fin k, (1 : ℝ) ^ e0 i = p.coeff e0 := by simp
    calc 0 < p.coeff e0 := hpos
      _ = p.coeff e0 * ∏ i : Fin k, (1 : ℝ) ^ e0 i := hterm.symm
      _ ≤ ∑ e ∈ p.support, p.coeff e * ∏ i : Fin k, (1 : ℝ) ^ e i :=
          Finset.single_le_sum (fun e _ => mul_nonneg (hnn e) (by simp)) he0
  have hzero_R : ∀ n : ℕ, MvPolynomial.aeval (fun i => z0 i / ((n + 1 : ℕ) : ℂ) + 1) p = 0 := by
    intro n
    have hn_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h1 := congrArg (Polynomial.eval (((n + 1 : ℕ) : ℂ))) h0
    rw [Polynomial.eval_zero, eval_lineSlice] at h1
    have hsmul : (fun i => z0 i + ((n + 1 : ℕ) : ℂ)) =
        (fun i => ((n + 1 : ℕ) : ℂ) * (z0 i / ((n + 1 : ℕ) : ℂ) + 1)) := by
      ext i; field_simp [hn_ne]
    rw [hsmul, aeval_smul_homogeneous hhom] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hn_ne)
  have hcont : Continuous (fun v : Fin k → ℂ => MvPolynomial.aeval v p) := by
    have hfun : (fun v : Fin k → ℂ => MvPolynomial.aeval v p) =
        fun v => ∑ e ∈ p.support, ((p.coeff e : ℂ) * e.prod (fun i m => (v i) ^ m)) := by
      ext v; conv_lhs => rw [p.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro e _
      rw [MvPolynomial.aeval_monomial]; rfl
    rw [hfun]
    refine vdw_continuous_sum (s := p.support) fun e _ => Continuous.mul continuous_const ?_
    unfold Finsupp.prod
    exact vdw_continuous_prod (s := e.support) (fun i _ => (continuous_apply i).pow (e i))
  have htend_v : Tendsto (fun n : ℕ => fun i : Fin k => z0 i / ((n + 1 : ℕ) : ℂ) + 1)
      atTop (nhds (fun _ : Fin k => (1 : ℂ))) := by
    rw [tendsto_pi_nhds]; intro i
    have hdiv : Tendsto (fun n : ℕ => z0 i / ((n + 1 : ℕ) : ℂ)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun n : ℕ => ‖z0 i / ((n + 1 : ℕ) : ℂ)‖) =
          fun n => ‖z0 i‖ / ((n + 1 : ℕ) : ℝ) := by
        ext n; rw [norm_div, Complex.norm_natCast]
      rw [hnorm]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using hdiv.add tendsto_const_nhds
  have htend_val : Tendsto (fun n : ℕ => MvPolynomial.aeval (fun i => z0 i / ((n + 1 : ℕ) : ℂ) + 1) p)
      atTop (nhds (MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) p)) :=
    (hcont.tendsto _).comp htend_v
  have hzero_lim : MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) p = 0 := by
    have hconst0 : (fun n : ℕ => MvPolynomial.aeval (fun i => z0 i / ((n + 1 : ℕ) : ℂ) + 1) p) =
        fun _ => (0 : ℂ) := funext hzero_R
    rw [hconst0] at htend_val
    exact tendsto_nhds_unique htend_val tendsto_const_nhds
  rw [vdw_aeval_one_eq_eval_one] at hzero_lim
  exact ne_of_gt heval1_pos (Complex.ofReal_injective hzero_lim)

/-- Auxiliary RingHom evaluating `x_0..x_{k-1}` at `z0 i + X` and `x_last` at `C w`. -/
private noncomputable def lineSliceParamHom {k : ℕ} (z0 : Fin k → ℂ) (w : ℂ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (Fin.snoc (α := fun _ => Polynomial ℂ) (fun i : Fin k => Polynomial.C (z0 i) + Polynomial.X)
      (Polynomial.C w))

private lemma eval_lineSliceParam {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (z0 : Fin k → ℂ) (w t : ℂ) :
    (lineSliceParamHom z0 w p).eval t =
      MvPolynomial.aeval (Fin.snoc (α := fun _ => ℂ) (fun i => z0 i + t) w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineSliceParamHom]
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hq]
    refine congrArg (_ * ·) ?_
    simp only [lineSliceParamHom, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma lineSliceParam_decomp {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (z0 : Fin k → ℂ) (w : ℂ) :
    lineSliceParamHom z0 w p =
      ∑ e ∈ p.support,
        Polynomial.C (w ^ e (Fin.last k)) *
        lineSliceHom z0 (MvPolynomial.monomial
          (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (p.coeff e)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [lineSliceParamHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, vdw_prod_snoc,
    lineSliceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  simp only [map_pow]
  ring

private lemma lineSliceParam_natDegree_le {k d : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous d) (z0 : Fin k → ℂ) (w : ℂ) :
    (lineSliceParamHom z0 w p).natDegree ≤ d := by
  rw [lineSliceParam_decomp]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hdeg_e := vdw_isHomogeneous_sum_eq hhom he
  have hle : (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).sum (fun _ n => n) ≤ d := by
    rw [← hdeg_e]
    have hsplit : e.sum (fun _ n => n) =
        (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).sum (fun _ n => n) +
        e (Fin.last k) := by
      have h1 : e.sum (fun _ n => n) = ∑ i : Fin (k + 1), e i := by
        unfold Finsupp.sum
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
      have h2 : (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).sum (fun _ n => n) =
          ∑ j : Fin k, e (Fin.castSucc j) := by
        unfold Finsupp.sum
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simpa [Finsupp.comapDomain_apply] using Finsupp.notMem_support_iff.mp hj
      rw [h1, h2, Fin.sum_univ_castSucc]
    omega
  set d' := (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).sum (fun _ n => n)
  have hhom_m : (MvPolynomial.monomial
      (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (p.coeff e)).IsHomogeneous d' := by
    intro u hu
    rw [MvPolynomial.coeff_monomial] at hu
    split_ifs at hu with h
    · subst h; exact vdw_weight_one_eq_sum _
    · exact absurd rfl hu
  exact le_trans (lineSlice_natDegree_le hhom_m z0) hle

private lemma lineSlice_evalLastZero {k : ℕ} (q : MvPolynomial (Fin (k + 1)) ℝ) (z0 : Fin k → ℂ) :
    lineSliceHom z0 (evalLastZeroHom k q) = lineSliceParamHom z0 0 q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lineSliceHom, evalLastZeroHom, lineSliceParamHom]
  | add r s hr hs => simp [hr, hs]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, hr]
    refine congrArg (_ * ·) ?_
    simp only [lineSliceHom, evalLastZeroHom, lineSliceParamHom, MvPolynomial.eval₂Hom_X']
    refine Fin.lastCases ?_ ?_ i <;> simp

/-- **Real-Stability Preservation under `pderiv (Fin.last k)`**. -/
private theorem pderiv_realStable {k d : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous d) (hnn : NonnegCoeffs p) (hstab : IsRealStable p)
    (hdp_ne : MvPolynomial.pderiv (Fin.last k) p ≠ 0) :
    IsRealStable (MvPolynomial.pderiv (Fin.last k) p) := by
  have hex_pos : ∃ e ∈ p.support, 0 < e (Fin.last k) := by
    by_contra hall; push Not at hall
    apply hdp_ne; ext e
    rw [MvPolynomial.coeff_pderiv]
    by_cases hmem : e + Finsupp.single (Fin.last k) 1 ∈ p.support
    · have h0 := hall _ hmem
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0; omega
    · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]; rfl
  let degSet : Finset ℕ := p.support.image (fun e => e (Fin.last k))
  have hdeg_ne : degSet.Nonempty := by
    rcases hex_pos with ⟨e, he, _⟩; exact ⟨e (Fin.last k), Finset.mem_image_of_mem _ he⟩
  set m : ℕ := degSet.max' hdeg_ne
  have hm_pos : 1 ≤ m := by
    rcases hex_pos with ⟨e, he, hpos⟩
    exact le_trans hpos (Finset.le_max' degSet _ (Finset.mem_image_of_mem _ he))
  have hm_le : ∀ e ∈ p.support, e (Fin.last k) ≤ m := fun e he =>
    Finset.le_max' degSet _ (Finset.mem_image_of_mem _ he)
  let am : MvPolynomial (Fin k) ℝ :=
    ∑ e ∈ p.support.filter (fun e => e (Fin.last k) = m),
      MvPolynomial.monomial (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (p.coeff e)
  have ham_coeff : ∀ e' : Fin k →₀ ℕ,
      am.coeff e' = p.coeff (e'.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) m) := by
    intro e'; dsimp [am]; rw [MvPolynomial.coeff_sum]
    set e_full := e'.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) m
    have huniq : ∀ e ∈ p.support.filter (fun e => e (Fin.last k) = m),
        Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn = e' ↔ e = e_full := by
      intro e he
      have hem : e (Fin.last k) = m := (Finset.mem_filter.mp he).2
      constructor
      · intro h; ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [e_full, hem, vdw_mapDomain_last_eq_zero]
        · intro j
          have hj := DFunLike.congr_fun h j
          simp only [Finsupp.comapDomain_apply] at hj
          simp [e_full, hj, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
            vdw_mapDomain_castSucc_apply]
      · intro h; subst h; ext j
        simp [e_full, Finsupp.comapDomain_apply, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
          vdw_mapDomain_castSucc_apply]
    by_cases hmem : e_full ∈ p.support.filter (fun e => e (Fin.last k) = m)
    · rw [Finset.sum_eq_single e_full]
      · rw [MvPolynomial.coeff_monomial]; simp [(huniq e_full hmem).mpr rfl]
      · intro e he hne; rw [MvPolynomial.coeff_monomial]; simp [mt (huniq e he).mp hne]
      · intro hnot; exact absurd hmem hnot
    · have hp0 : p.coeff e_full = 0 := by
        by_contra hnz; apply hmem; rw [Finset.mem_filter]
        exact ⟨MvPolynomial.mem_support_iff.mpr hnz, by simp [e_full, vdw_mapDomain_last_eq_zero]⟩
      rw [hp0]
      apply Finset.sum_eq_zero; intro e he
      rw [MvPolynomial.coeff_monomial]
      have : Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn ≠ e' :=
        fun h => hmem ((huniq e he).mp h ▸ he)
      simp [this]
  have ham_nn : NonnegCoeffs am := fun e' => by rw [ham_coeff]; exact hnn _
  have ham_ne : am ≠ 0 := by
    have hm_mem : m ∈ degSet := Finset.max'_mem degSet hdeg_ne
    rcases Finset.mem_image.mp hm_mem with ⟨e0, he0, he0m⟩
    intro h0
    have hc : am.coeff (Finsupp.comapDomain Fin.castSucc e0 (Fin.castSucc_injective k).injOn) = 0 := by
      rw [h0]; rfl
    rw [ham_coeff] at hc
    have heq : (Finsupp.comapDomain Fin.castSucc e0 (Fin.castSucc_injective k).injOn).mapDomain Fin.castSucc +
        Finsupp.single (Fin.last k) m = e0 := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [he0m, vdw_mapDomain_last_eq_zero]
      · intro j
        simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j),
          vdw_mapDomain_castSucc_apply, Finsupp.comapDomain_apply]
    rw [heq] at hc
    exact MvPolynomial.mem_support_iff.mp he0 hc
  have ham_hom : am.IsHomogeneous (d - m) := by
    intro e' he'
    rw [ham_coeff] at he'
    have hdeg := vdw_isHomogeneous_sum_eq hhom (MvPolynomial.mem_support_iff.mpr he')
    have hsum : (e'.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) m).sum (fun _ n => n) =
        e'.sum (fun _ n => n) + m := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    rw [vdw_weight_one_eq_sum]
    omega
  have ham_stab : IsRealStable am := by
    intro z' hz'
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin k, δ ≤ (z' i).im := by
      cases k with
      | zero => exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
      | succ r =>
        set δ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun i : Fin (r + 1) => (z' i).im)
        exact ⟨δ, (Finset.lt_inf'_iff _).mpr (fun i _ => hz' i),
          fun i => Finset.inf'_le (fun j => (z' j).im) (Finset.mem_univ i)⟩
    rcases hex_δ with ⟨δ, hδ_pos, hδ_le⟩
    let z0 : Fin k → ℂ := fun i => z' i - ⟨0, δ / 2⟩
    have hz0_im : ∀ i : Fin k, 0 < (z0 i).im := fun i => by
      simp [z0]; linarith [hδ_le i]
    let f_seq : ℕ → Polynomial ℂ := fun n =>
      Polynomial.C ((((n + 1 : ℕ) : ℂ) * Complex.I) ^ m)⁻¹ *
      lineSliceParamHom z0 (((n + 1 : ℕ) : ℂ) * Complex.I) p
    have hf_stab : ∀ n (t : ℂ), 0 < t.im → (f_seq n).eval t ≠ 0 := by
      intro n t ht
      dsimp [f_seq]
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lineSliceParam]
      apply mul_ne_zero
      · apply inv_ne_zero; apply pow_ne_zero
        exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) Complex.I_ne_zero
      · apply hstab
        intro j; refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Complex.mul_im, Complex.natCast_re, Complex.I_im, mul_one,
            Complex.natCast_im, Complex.I_re, mul_zero, add_zero]
          exact_mod_cast Nat.succ_pos n
        · intro i; simp only [Fin.snoc_castSucc, Complex.add_im]; linarith [hz0_im i]
    have hf_deg : ∀ n, (f_seq n).natDegree ≤ d := fun n =>
      le_trans (Polynomial.natDegree_C_mul_le _ _) (lineSliceParam_natDegree_le hhom z0 _)
    have hf_tend : ∀ r : ℕ,
        Tendsto (fun n => (f_seq n).coeff r) atTop (nhds ((lineSliceHom z0 am).coeff r)) := by
      intro r
      have hlhs : (fun n => (f_seq n).coeff r) = fun n =>
          ∑ e ∈ p.support,
            ((((n + 1 : ℕ) : ℂ) * Complex.I) ^ e (Fin.last k) /
              (((n + 1 : ℕ) : ℂ) * Complex.I) ^ m) *
            (lineSliceHom z0 (MvPolynomial.monomial
              (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (p.coeff e))).coeff r := by
        ext n; dsimp [f_seq]
        rw [lineSliceParam_decomp, Finset.mul_sum, vdw_poly_sum_coeff]
        apply Finset.sum_congr rfl; intro e _
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, div_eq_inv_mul]
      have hrhs : (lineSliceHom z0 am).coeff r =
          ∑ e ∈ p.support,
            (if e (Fin.last k) = m then (1 : ℂ) else 0) *
            (lineSliceHom z0 (MvPolynomial.monomial
              (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (p.coeff e))).coeff r := by
        dsimp [am]
        rw [map_sum, vdw_poly_sum_coeff, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro e _
        split_ifs <;> simp
      rw [hlhs, hrhs]
      refine vdw_tendsto_sum (s := p.support) fun e he => Tendsto.mul_const _ ?_
      have hle : e (Fin.last k) ≤ m := hm_le e he
      by_cases heq : e (Fin.last k) = m
      · simp only [heq, ↓reduceIte]
        have hconst : (fun n : ℕ => ((((n + 1 : ℕ) : ℂ) * Complex.I) ^ m /
            (((n + 1 : ℕ) : ℂ) * Complex.I) ^ m)) = fun _ => 1 := by
          ext n; apply div_self; apply pow_ne_zero
          exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) Complex.I_ne_zero
        rw [hconst]; exact tendsto_const_nhds
      · simp only [heq, ↓reduceIte]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : (fun n : ℕ => ‖(((n + 1 : ℕ) : ℂ) * Complex.I) ^ e (Fin.last k) /
            (((n + 1 : ℕ) : ℂ) * Complex.I) ^ m‖) =
            fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m - e (Fin.last k)) := by
          ext n
          rw [norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
          have hpow_split : ((n + 1 : ℕ) : ℝ) ^ m =
              ((n + 1 : ℕ) : ℝ) ^ e (Fin.last k) * ((n + 1 : ℕ) : ℝ) ^ (m - e (Fin.last k)) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [hpow_split, div_mul_eq_div_div, div_self (by positivity)]
        rw [hnorm_eq]
        have hge : ∀ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m - e (Fin.last k)) ≤
            (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n =>
          one_div_le_one_div_of_le (by positivity)
            (le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) (by omega))
        exact squeeze_zero (fun _ => by positivity) hge
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hres := hurwitz_poly_im_le_zero hf_deg
      (le_trans (lineSlice_natDegree_le ham_hom z0) (Nat.sub_le d m))
      (lineSlice_ne_zero_of_nonneg ham_hom ham_nn ham_ne z0)
      hf_tend hf_stab ⟨0, δ / 2⟩ (by dsimp; linarith)
    rw [eval_lineSlice] at hres
    have hz_eq : (fun i => z0 i + ⟨0, δ / 2⟩) = z' := by ext i <;> simp [z0]
    rwa [hz_eq] at hres
  -- Step 3: Gauss–Lucas on complexSliceHom z' p
  intro z hz
  let z' : Fin k → ℂ := fun i => z (Fin.castSucc i)
  have hz' : ∀ i, 0 < (z' i).im := fun i => hz (Fin.castSucc i)
  have hcm_eq : (complexSliceHom z' p).coeff m = MvPolynomial.aeval z' am := by
    have hcs_decomp : complexSliceHom z' p =
        ∑ e ∈ p.support,
          Polynomial.C ((p.coeff e : ℂ) *
            ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
              fun j s => (z' j) ^ s)) * Polynomial.X ^ e (Fin.last k) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro e _
      rw [complexSliceHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, vdw_prod_snoc]
      have hprod : ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j s => (Polynomial.C (z' j)) ^ s) =
          Polynomial.C ((Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn).prod
            fun j s => (z' j) ^ s) := by
        unfold Finsupp.prod; rw [map_prod]
        apply Finset.prod_congr rfl; intro j _; rw [map_pow]
      rw [hprod]
      have hcoe : (Polynomial.C.comp (algebraMap ℝ ℂ)) (p.coeff e) = Polynomial.C (p.coeff e : ℂ) := rfl
      rw [hcoe, map_mul]
      ring
    rw [hcs_decomp, vdw_poly_sum_coeff]
    dsimp [am]
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro e _
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : e (Fin.last k) = m
    · rw [if_pos h.symm, if_pos h, MvPolynomial.aeval_monomial]; rfl
    · rw [if_neg (Ne.symm h), if_neg h]
  have hcm_ne : (complexSliceHom z' p).coeff m ≠ 0 := by rw [hcm_eq]; exact ham_stab z' hz'
  have hdeg_ge : 1 ≤ (complexSliceHom z' p).natDegree :=
    le_trans hm_pos (Polynomial.le_natDegree_of_ne_zero hcm_ne)
  have hslice_stab : ∀ w : ℂ, 0 < w.im → (complexSliceHom z' p).eval w ≠ 0 := by
    intro w hw; rw [eval_complexSlice]; apply hstab
    intro j; refine Fin.lastCases ?_ ?_ j
    · simpa using hw
    · intro i; simpa using hz' i
  have hgl := poly_deriv_no_root_upperHalf hdeg_ge hslice_stab (z (Fin.last k)) (hz (Fin.last k))
  rw [derivative_complexSlice, eval_complexSlice] at hgl
  have hsnoc : Fin.snoc (α := fun _ => ℂ) z' (z (Fin.last k)) = z := by
    ext j; refine Fin.lastCases ?_ ?_ j <;> simp [z']
  rwa [hsnoc] at hgl

/-- **Real-Stability Preservation under `dropLastDeriv`**. -/
private theorem dropLastDeriv_realStable {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℝ}
    (hhom : p.IsHomogeneous (k + 1)) (hnn : NonnegCoeffs p) (hstab : IsRealStable p)
    (hq_ne : dropLastDeriv p ≠ 0) :
    IsRealStable (dropLastDeriv p) := by
  have hdp_ne : MvPolynomial.pderiv (Fin.last k) p ≠ 0 := by
    intro h0; apply hq_ne; unfold dropLastDeriv; rw [h0, map_zero]
  have hdp_stab : IsRealStable (MvPolynomial.pderiv (Fin.last k) p) :=
    pderiv_realStable hhom hnn hstab hdp_ne
  have hq_hom : (dropLastDeriv p).IsHomogeneous k := isHomogeneous_dropLastDeriv hhom
  have hq_nn : NonnegCoeffs (dropLastDeriv p) := nonnegCoeffs_dropLastDeriv hnn
  have hdp_hom : (MvPolynomial.pderiv (Fin.last k) p).IsHomogeneous k := by
    intro e he
    rw [MvPolynomial.coeff_pderiv] at he
    have hcoeff_ne : p.coeff (e + Finsupp.single (Fin.last k) 1) ≠ 0 := left_ne_zero_of_mul he
    have hdeg := vdw_isHomogeneous_sum_eq hhom (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
    have hsum : (e + Finsupp.single (Fin.last k) 1).sum (fun _ n => n) = e.sum (fun _ n => n) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [vdw_weight_one_eq_sum]
    omega
  intro z hz
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin k, δ ≤ (z i).im := by
    cases k with
    | zero => exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
    | succ r =>
      set δ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun i : Fin (r + 1) => (z i).im)
      exact ⟨δ, (Finset.lt_inf'_iff _).mpr (fun i _ => hz i),
        fun i => Finset.inf'_le (fun j => (z j).im) (Finset.mem_univ i)⟩
  rcases hex_δ with ⟨δ, hδ_pos, hδ_le⟩
  let z0 : Fin k → ℂ := fun i => z i - ⟨0, δ / 2⟩
  have hz0_im : ∀ i : Fin k, 0 < (z0 i).im := fun i => by
    simp [z0]; linarith [hδ_le i]
  set dp := MvPolynomial.pderiv (Fin.last k) p
  let f_seq : ℕ → Polynomial ℂ := fun n => lineSliceParamHom z0 (Complex.I / ((n + 1 : ℕ) : ℂ)) dp
  have hf_stab : ∀ n (t : ℂ), 0 < t.im → (f_seq n).eval t ≠ 0 := by
    intro n t ht
    dsimp [f_seq]; rw [eval_lineSliceParam]
    apply hdp_stab; intro j; refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, Complex.div_natCast_im, Complex.I_im]
      exact div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos n)
    · intro i; simp only [Fin.snoc_castSucc, Complex.add_im]; linarith [hz0_im i]
  have hf_deg : ∀ n, (f_seq n).natDegree ≤ k := fun n =>
    lineSliceParam_natDegree_le hdp_hom z0 _
  have hf_tend : ∀ r : ℕ,
      Tendsto (fun n => (f_seq n).coeff r) atTop
        (nhds ((lineSliceHom z0 (dropLastDeriv p)).coeff r)) := by
    intro r
    have h1 : (fun n => (f_seq n).coeff r) = fun n =>
        ∑ e ∈ dp.support, (Complex.I / ((n + 1 : ℕ) : ℂ)) ^ e (Fin.last k) *
          (lineSliceHom z0 (MvPolynomial.monomial
            (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (dp.coeff e))).coeff r := by
      ext n; dsimp [f_seq]; rw [lineSliceParam_decomp, vdw_poly_sum_coeff]
      apply Finset.sum_congr rfl; intro e _; rw [Polynomial.coeff_C_mul]
    have h2 : (lineSliceHom z0 (dropLastDeriv p)).coeff r =
        ∑ e ∈ dp.support, ((0 : ℂ) ^ e (Fin.last k)) *
          (lineSliceHom z0 (MvPolynomial.monomial
            (Finsupp.comapDomain Fin.castSucc e (Fin.castSucc_injective k).injOn) (dp.coeff e))).coeff r := by
      unfold dropLastDeriv
      rw [lineSlice_evalLastZero, lineSliceParam_decomp, vdw_poly_sum_coeff]
      apply Finset.sum_congr rfl; intro e _; rw [Polynomial.coeff_C_mul]
    rw [h1, h2]
    refine vdw_tendsto_sum (s := dp.support) fun e _ => Tendsto.mul_const _ ?_
    have hbase : Tendsto (fun n : ℕ => Complex.I / ((n + 1 : ℕ) : ℂ)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun n : ℕ => ‖Complex.I / ((n + 1 : ℕ) : ℂ)‖) =
          fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        ext n; rw [norm_div, Complex.norm_I, Complex.norm_natCast]
      rw [this]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact hbase.pow (e (Fin.last k))
  have hres := hurwitz_poly_im_le_zero hf_deg (lineSlice_natDegree_le hq_hom z0)
    (lineSlice_ne_zero_of_nonneg hq_hom hq_nn hq_ne z0)
    hf_tend hf_stab ⟨0, δ / 2⟩ (by dsimp; linarith)
  rw [eval_lineSlice] at hres
  have hz_eq : (fun i => z0 i + ⟨0, δ / 2⟩) = z := by ext i <;> simp [z0]
  rwa [hz_eq] at hres

/-- **Gurvits' Core Induction Theorem**. -/
theorem gurvits_poly_induction : ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ),
    p.IsHomogeneous k → NonnegCoeffs p → IsRealStable p →
    ((Nat.factorial k : ℝ) / (k : ℝ) ^ k) * polyCap p ≤
      p.coeff (∑ i : Fin k, Finsupp.single i 1) := by
  intro k
  induction k with
  | zero =>
    intro p _ _ _
    have hp_const : p = MvPolynomial.C (p.coeff 0) := by
      ext e; have he0 : e = 0 := by ext i; exact Fin.elim0 i
      subst he0; simp
    have hcap_eq : polyCap p = p.coeff 0 := by
      unfold polyCap
      have hset : {y : ℝ | ∃ x : Fin 0 → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i} =
          {p.coeff 0} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, _, rfl⟩; rw [hp_const]; simp
        · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [hp_const]; simp⟩
      rw [hset, csInf_singleton]
    simp [hcap_eq]
  | succ r ih =>
    intro p hhom hnn hstab
    set q : MvPolynomial (Fin r) ℝ := dropLastDeriv p
    have hcoeff_eq : q.coeff (∑ i : Fin r, Finsupp.single i 1) =
        p.coeff (∑ i : Fin (r + 1), Finsupp.single i 1) := by
      dsimp [q]; rw [coeff_dropLastDeriv]
      congr 1; rw [Fin.sum_univ_castSucc]; congr 1
      rw [vdw_finsupp_mapDomain_sum]
      apply Finset.sum_congr rfl; intro i _; exact Finsupp.mapDomain_single
    have hcap_p_nn : 0 ≤ polyCap p := by
      unfold polyCap
      apply Real.sInf_nonneg
      rintro y ⟨x, hx, rfl⟩
      apply div_nonneg
      · rw [MvPolynomial.eval_eq']
        exact Finset.sum_nonneg (fun e _ => mul_nonneg (hnn e)
          (Finset.prod_nonneg (fun i _ => pow_nonneg (le_of_lt (hx i)) _)))
      · exact Finset.prod_nonneg (fun i _ => le_of_lt (hx i))
    have hcap_p_bdd : BddBelow
        {y : ℝ | ∃ x : Fin (r + 1) → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i} := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      apply div_nonneg
      · rw [MvPolynomial.eval_eq']
        exact Finset.sum_nonneg (fun e _ => mul_nonneg (hnn e)
          (Finset.prod_nonneg (fun i _ => pow_nonneg (le_of_lt (hx i)) _)))
      · exact Finset.prod_nonneg (fun i _ => le_of_lt (hx i))
    have hcap_step : (((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r) * polyCap p ≤ polyCap q := by
      conv_rhs => unfold polyCap
      apply le_csInf
      · exact ⟨MvPolynomial.eval (fun _ => 1) q / ∏ _ : Fin r, (1 : ℝ),
          fun _ => 1, fun _ => zero_lt_one, rfl⟩
      · rintro y ⟨x, hx, rfl⟩
        have hpx_pos : 0 < ∏ i : Fin r, x i := Finset.prod_pos (fun i _ => hx i)
        have hC_bound : ∀ t : ℝ, 0 < t → polyCap p * (∏ i : Fin r, x i) ≤ (realSliceHom x p).eval t / t := by
          intro t ht
          have hsnoc_pos : ∀ j : Fin (r + 1), 0 < Fin.snoc (α := fun _ => ℝ) x t j := fun j =>
            Fin.lastCases (by simpa using ht) (fun i => by simpa using hx i) j
          have hle : polyCap p ≤ MvPolynomial.eval (Fin.snoc (α := fun _ => ℝ) x t) p /
              ∏ j, Fin.snoc (α := fun _ => ℝ) x t j :=
            csInf_le hcap_p_bdd ⟨Fin.snoc (α := fun _ => ℝ) x t, hsnoc_pos, rfl⟩
          rw [Fin.prod_univ_castSucc] at hle
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hle
          rw [← eval_realSlice, div_mul_eq_div_div, div_right_comm] at hle
          exact (le_div_iff₀ hpx_pos).mp hle
        have huni := gurvits_univariate_lemma (d := r + 1) (Nat.succ_pos r)
          (realSlice_natDegree_le hhom x)
          (realSlice_coeff_nonneg hnn (fun i => le_of_lt (hx i)))
          (realSlice_no_root_upperHalf hhom hstab hx) hC_bound
        simp only [Nat.add_sub_cancel] at huni
        rw [← eval_dropLastDeriv] at huni
        rw [le_div_iff₀ hpx_pos, mul_assoc]
        exact huni
    by_cases hq0 : q = 0
    · have hcap_q0 : polyCap q = 0 := by
        rw [hq0]; unfold polyCap
        have hset : {y : ℝ | ∃ x : Fin r → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x 0 / ∏ i, x i} =
            {0} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, map_zero, zero_div]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun _ => 1, fun _ => zero_lt_one, h⟩⟩
        rw [hset, csInf_singleton]
      rw [hcap_q0] at hcap_step
      have hprod_le : (((Nat.factorial (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1))) * polyCap p ≤ 0 := by
        cases r with
        | zero =>
          simp only [pow_zero, one_mul] at hcap_step
          have h0 : polyCap p = 0 := le_antisymm hcap_step hcap_p_nn
          simp [h0]
        | succ r' =>
          have hc_pos : 0 < (((r' + 1 : ℕ) : ℝ) / ((r' + 2 : ℕ) : ℝ)) ^ (r' + 1) := by positivity
          have h0 : polyCap p = 0 := le_antisymm (nonpos_of_mul_nonpos_right hcap_step hc_pos) hcap_p_nn
          simp [h0]
      exact le_trans hprod_le (hnn _)
    · have hq_hom : q.IsHomogeneous r := isHomogeneous_dropLastDeriv hhom
      have hq_nn : NonnegCoeffs q := nonnegCoeffs_dropLastDeriv hnn
      have hq_stab : IsRealStable q := dropLastDeriv_realStable hhom hnn hstab hq0
      have hih := ih q hq_hom hq_nn hq_stab
      rw [hcoeff_eq] at hih
      have htele : ((Nat.factorial (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
          ((Nat.factorial r : ℝ) / (r : ℝ) ^ r) * (((r : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ r) := by
        cases r with
        | zero => simp
        | succ r' =>
          have hr_pos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
          have hr1_pos : (0 : ℝ) < ((r' + 2 : ℕ) : ℝ) := by positivity
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_pow]
          field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos]
      rw [htele, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hcap_step (by positivity)) hih

/-! ### 4. Application to Matrices: Gurvits' Inequality & Egorychev–Falikman -/

noncomputable def permPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

private lemma permPoly_isHomogeneous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (permPoly A).IsHomogeneous n := by
  unfold permPoly
  have hhom' : (∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).IsHomogeneous
      (∑ _i : Fin n, 1) := by
    apply MvPolynomial.IsHomogeneous.prod; intro i _
    apply MvPolynomial.IsHomogeneous.sum; intro j _
    have h1 : (MvPolynomial.C (A i j) : MvPolynomial (Fin n) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    simpa using h1.mul h2
  simpa using hhom'

private lemma permPoly_nonnegCoeffs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : NonnegCoeffs (permPoly A) := by
  unfold permPoly
  rw [Fintype.prod_sum]
  intro d; rw [MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg; intro f _
  have hprod : (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, vdw_monomial_prod_X,
      MvPolynomial.C_mul_monomial, mul_one]
  rw [hprod, MvPolynomial.coeff_monomial]
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => hA i (f i))
  · exact le_rfl

private lemma permPoly_isRealStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < ∑ j, A i j) :
    IsRealStable (permPoly A) := by
  intro z hz
  unfold permPoly
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_sum]
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.zero_im] at him
  have him_sum : (∑ j : Fin n, MvPolynomial.aeval z (MvPolynomial.C (A i j) * MvPolynomial.X j)).im =
      ∑ j : Fin n, A i j * (z j).im := by
    have hsum_im : ∀ (s : Finset (Fin n)) (g : Fin n → ℂ), (∑ j ∈ s, g j).im = ∑ j ∈ s, (g j).im := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_im]; apply Finset.sum_congr rfl; intro j _; simp
  rw [him_sum] at him
  have hex : ∃ j0 : Fin n, 0 < A i j0 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun j _ => hall j), hrow i]
  rcases hex with ⟨j0, hj0⟩
  have hpos : 0 < ∑ j : Fin n, A i j * (z j).im :=
    lt_of_lt_of_le (mul_pos hj0 (hz j0))
      (Finset.single_le_sum (fun j _ => mul_nonneg (hA i j) (le_of_lt (hz j))) (Finset.mem_univ j0))
  linarith

private lemma permPoly_coeff_multilinear {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (permPoly A).coeff (∑ j : Fin n, Finsupp.single j 1) = A.permanent := by
  unfold permPoly Matrix.permanent
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ f : Fin n → Fin n,
      (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)).coeff
        (∑ j : Fin n, Finsupp.single j 1) =
      if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0 := by
    intro f
    have hprod : (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i)) =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
      rw [Finset.prod_mul_distrib, ← map_prod, vdw_monomial_prod_X,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod, MvPolynomial.coeff_monomial]
    have hiff : (∑ i : Fin n, Finsupp.single (f i) 1) = (∑ j : Fin n, Finsupp.single j 1) ↔
        Function.Bijective f := by
      have hval : ∀ j : Fin n, (∑ i : Fin n, Finsupp.single (f i) 1) j =
          (Finset.univ.filter (fun i : Fin n => f i = j)).card := by
        intro j; rw [vdw_finsupp_sum_apply]; simp_rw [Finsupp.single_apply]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hrhs : ∀ j : Fin n, (∑ k : Fin n, Finsupp.single k 1) j = 1 := by
        intro j; rw [vdw_finsupp_sum_apply]; simp_rw [Finsupp.single_apply]
        rw [Finset.sum_ite_eq' Finset.univ j (fun _ => 1)]; simp
      constructor
      · intro heq
        have hsurj : Function.Surjective f := by
          intro j
          have hj := DFunLike.congr_fun heq j
          rw [hval j, hrhs j] at hj
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i => f i = j)).card)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro hbij
        ext j; rw [hval j, hrhs j]
        obtain ⟨i0, hi0⟩ := hbij.2 j
        have hsing : Finset.univ.filter (fun i : Fin n => f i = j) = {i0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hbij.1 (h.trans hi0.symm), fun h => h ▸ hi0⟩
        rw [hsing, Finset.card_singleton]
    by_cases hb : Function.Bijective f
    · rw [if_pos (hiff.mpr hb), if_pos hb]
    · rw [if_neg (mt hiff.mp hb), if_neg hb]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf => (Equiv.ofBijective f (Finset.mem_filter.mp hf).2).symm) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro f₁ hf₁ f₂ hf₂ h
    have hinv : Equiv.ofBijective f₁ (Finset.mem_filter.mp hf₁).2 =
        Equiv.ofBijective f₂ (Finset.mem_filter.mp hf₂).2 := Equiv.symm_bijective.1 h
    funext i
    exact congrArg (fun σ : Equiv.Perm (Fin n) => σ i) hinv
  · intro σ _
    refine ⟨σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.symm.bijective⟩, ?_⟩
    have hEq : Equiv.ofBijective (σ.symm : Fin n → Fin n) σ.symm.bijective = σ.symm := by
      ext i; rfl
    rw [hEq, Equiv.symm_symm]
  · intro f hf
    let e := Equiv.ofBijective f (Finset.mem_filter.mp hf).2
    refine Fintype.prod_equiv e (fun i => A i (f i)) (fun j => A (e.symm j) j) ?_
    intro i
    show A i (f i) = A (e.symm (e i)) (e i)
    rw [e.symm_apply_apply]; rfl

private lemma polyCap_permPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    polyCap (permPoly A) = cap A := by
  unfold polyCap cap capObj permPoly
  congr 1; ext y
  simp only [Set.mem_ofPred_eq]
  constructor <;> (rintro ⟨x, hx, rfl⟩; refine ⟨x, hx, ?_⟩; congr 1; simp [map_prod, map_sum])

/-- **Gurvits' Permanent–Capacity Inequality (2008), completely proved from scratch**. -/
theorem gurvits_perm_ge_cap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < ∑ j, A i j) :
    ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * cap A ≤ A.permanent := by
  rw [← polyCap_permPoly A, ← permPoly_coeff_multilinear A]
  exact gurvits_poly_induction n (permPoly A)
    (permPoly_isHomogeneous A) (permPoly_nonnegCoeffs hA) (permPoly_isRealStable hA hrow)

/-- **Egorychev–Falikman / van der Waerden Theorem (1981), completely proved from scratch**. -/
theorem egorychev_falikman_proved (n : ℕ) : EgorychevFalikman n := by
  intro P ⟨hP_nn, hP_row, hP_col⟩
  have hrow_pos : ∀ i : Fin n, 0 < ∑ j : Fin n, P i j := fun i => by rw [hP_row i]; exact zero_lt_one
  have hcap_ge : (1 : ℝ) ≤ cap P := by
    unfold cap
    apply le_csInf
    · exact ⟨capObj P (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      have hnum_pos : ∀ i : Fin n, 0 < ∑ j : Fin n, P i j * x j := fun i => by
        have hex : ∃ j, 0 < P i j := by
          by_contra hall; push Not at hall
          linarith [Finset.sum_nonpos (s := Finset.univ) (fun j _ => hall j), hrow_pos i]
        rcases hex with ⟨j0, hj0⟩
        exact lt_of_lt_of_le (mul_pos hj0 (hx j0))
          (Finset.single_le_sum (fun j _ => mul_nonneg (hP_nn i j) (le_of_lt (hx j)))
            (Finset.mem_univ j0))
      have hcapObj_pos : 0 < capObj P x :=
        div_pos (Finset.prod_pos (fun i _ => hnum_pos i)) (Finset.prod_pos (fun i _ => hx i))
      have hlog_ge : 0 ≤ Real.log (capObj P x) := by
        unfold capObj
        rw [Real.log_div (ne_of_gt (Finset.prod_pos (fun i _ => hnum_pos i)))
            (ne_of_gt (Finset.prod_pos (fun i _ => hx i))),
          Real.log_prod (fun i _ => ne_of_gt (hnum_pos i)),
          Real.log_prod (fun i _ => ne_of_gt (hx i)), sub_nonneg]
        have hstep : ∀ i : Fin n, ∑ j : Fin n, P i j * Real.log (x j) ≤
            Real.log (∑ j : Fin n, P i j * x j) := by
          intro i
          have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j => P i j) x
            (fun j _ => hP_nn i j) (hP_row i) (fun j _ => le_of_lt (hx j))
          have hgm_pos : 0 < ∏ j : Fin n, x j ^ P i j :=
            Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (hx j) _)
          have hlog := Real.log_le_log hgm_pos ham
          rw [Real.log_prod (fun j _ => ne_of_gt (Real.rpow_pos_of_pos (hx j) _))] at hlog
          have hrpow : ∀ j : Fin n, Real.log (x j ^ P i j) = P i j * Real.log (x j) := fun j =>
            Real.log_rpow (hx j) _
          simpa [hrpow] using hlog
        calc ∑ j : Fin n, Real.log (x j)
            = ∑ j : Fin n, (∑ i : Fin n, P i j) * Real.log (x j) := by
              apply Finset.sum_congr rfl; intro j _; rw [hP_col j, one_mul]
          _ = ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log (x j) := by
              simp_rw [Finset.sum_mul]; exact Finset.sum_comm
          _ ≤ ∑ i : Fin n, Real.log (∑ j : Fin n, P i j * x j) :=
              Finset.sum_le_sum (fun i _ => hstep i)
      exact (Real.log_le_log_iff zero_lt_one hcapObj_pos).mp (by simpa using hlog_ge)
  have hgurv := gurvits_perm_ge_cap hP_nn hrow_pos
  have hfac_nn : 0 ≤ (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by positivity
  calc (Nat.factorial n : ℝ) / (n : ℝ) ^ n
      = ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * 1 := (mul_one _).symm
    _ ≤ ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) * cap P :=
        mul_le_mul_of_nonneg_left hcap_ge hfac_nn
    _ ≤ P.permanent := hgurv

end ToeplitzPerm
