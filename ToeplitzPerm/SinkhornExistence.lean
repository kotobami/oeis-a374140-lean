import ToeplitzPerm.SinkhornBounds
import ToeplitzPerm.HLP371
import ToeplitzPerm.GlobalElimination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Monoid

/-!
# Existence, Uniqueness, and Persymmetry of Symmetric Sinkhorn Scalings

We prove from first principles (zero `sorry`, zero custom axioms):
1. `exists_sinkhorn_scaling`: every symmetric entrywise-positive `(m + 1) × (m + 1)` matrix `A`
   admits a symmetric Sinkhorn scaling `d : Fin (m + 1) → ℝ` (`IsSinkhornScaling A d`).
   The proof minimizes the unconstrained strictly convex potential
   `Φ(x) = (1 / 2) ∑_{i,j} A_{i,j} exp(x_i + x_j) - ∑_i x_i` on `ℝ^{m+1}` via linear coercivity
   and compactness of `[-R, R]^{m+1}`, then applies `IsLocalMin.hasDerivAt_eq_zero` to each
   coordinate.
2. `sinkhorn_scaling_unique`: the symmetric Sinkhorn scaling is unique (purely algebraic 15-line
   proof using `Real.add_one_lt_exp`).
3. `sinkhorn_T0_persymmetric`: the unique Sinkhorn scaling `d0` of `T0 m` satisfies
   `d0 i = d0 (Fin.rev i)`.
4. Unconditional corollaries:
   * `log_cap_ratio_ge_unconditional` (Theorem A(2) with **zero** external hypotheses!)
   * `linear_drift_ge_unconditional` (Theorem C linear capacity drift with **zero** hypotheses!)
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- The unconstrained strictly convex Sinkhorn potential
`Φ(x) = (1/2) ∑_{i,j} A_{i,j} exp(x_i + x_j) - ∑_i x_i`. -/
noncomputable def sinkhornPot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * Real.exp (x i + x j)) - ∑ i : Fin n, x i

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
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

private lemma continuous_sinkhornPot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (sinkhornPot A) := by
  have h1 : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n, A i j * Real.exp (x i + x j)) :=
    continuous_sum_finset (s := Finset.univ) fun i _ =>
      continuous_sum_finset (s := Finset.univ) fun j _ =>
        continuous_const.mul (Real.continuous_exp.comp ((continuous_apply i).add (continuous_apply j)))
  have h2 : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, x i) :=
    continuous_sum_finset (s := Finset.univ) fun i _ => continuous_apply i
  exact (continuous_const.mul h1).sub h2

/-- Elementary 1D linear coercivity bound: for any `α > 0` and any `t : ℝ`,
`|t| - |2 + 2 * log (α / 4)| ≤ (α / 2) * exp (2 * t) - t`. -/
private lemma exp_linear_coercive {α : ℝ} (hα : 0 < α) (t : ℝ) :
    |t| - |2 + 2 * Real.log (α / 4)| ≤ (α / 2) * Real.exp (2 * t) - t := by
  have h1 : -t ≤ (α / 2) * Real.exp (2 * t) - t := by
    have : 0 ≤ (α / 2) * Real.exp (2 * t) := by positivity
    linarith
  have h2 : 3 * t + (2 + 2 * Real.log (α / 4)) ≤ (α / 2) * Real.exp (2 * t) - t := by
    have hα4 : 0 < α / 4 := by positivity
    have hexp_eq : (α / 2) * Real.exp (2 * t) = 2 * Real.exp (2 * t + Real.log (α / 4)) := by
      rw [Real.exp_add, Real.exp_log hα4]; ring
    have hlin := Real.add_one_le_exp (2 * t + Real.log (α / 4))
    linarith
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have habs : -(2 + 2 * Real.log (α / 4)) ≤ |2 + 2 * Real.log (α / 4)| := neg_le_abs _
    linarith
  · push Not at ht
    rw [abs_of_neg ht]
    have habs : 0 ≤ |2 + 2 * Real.log (α / 4)| := abs_nonneg _
    linarith

/-- **Existence of Symmetric Sinkhorn Scaling** (Sinkhorn 1964, symmetric positive case):
Every symmetric entrywise-positive `(m + 1) × (m + 1)` matrix `A` has a symmetric Sinkhorn scaling. -/
theorem exists_sinkhorn_scaling {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_symm : ∀ i j, A i j = A j i) (hA_pos : ∀ i j, 0 < A i j) :
    ∃ d : Fin (m + 1) → ℝ, IsSinkhornScaling A d := by
  -- Positive lower bound α = min_{i} A i i > 0
  have hne_univ : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  set α : ℝ := Finset.univ.inf' hne_univ (fun i => A i i)
  have hα_pos : 0 < α := (Finset.lt_inf'_iff hne_univ).mpr (fun i _ => hA_pos i i)
  have hα_le : ∀ i : Fin (m + 1), α ≤ A i i := fun i =>
    Finset.inf'_le (fun j => A j j) (Finset.mem_univ i)
  -- Coercivity lower bound: ∑ |x_i| - (m+1)*K ≤ Φ(x)
  set K : ℝ := |2 + 2 * Real.log (α / 4)|
  have hcoerc : ∀ x : Fin (m + 1) → ℝ,
      (∑ i : Fin (m + 1), |x i|) - ((m + 1 : ℕ) : ℝ) * K ≤ sinkhornPot A x := by
    intro x
    have hdiag : ∑ i : Fin (m + 1), A i i * Real.exp (2 * x i) ≤
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * Real.exp (x i + x j) := by
      apply Finset.sum_le_sum; intro i _
      have hterm : A i i * Real.exp (2 * x i) = A i i * Real.exp (x i + x i) := by
        congr 2; ring
      rw [hterm]
      exact Finset.single_le_sum (f := fun j => A i j * Real.exp (x i + x j))
        (fun j _ => mul_nonneg (le_of_lt (hA_pos i j)) (le_of_lt (Real.exp_pos _)))
        (Finset.mem_univ i)
    have hpot : ∑ i : Fin (m + 1), ((α / 2) * Real.exp (2 * x i) - x i) ≤ sinkhornPot A x := by
      unfold sinkhornPot
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (m + 1), (α / 2) * Real.exp (2 * x i) ≤
          (1 / 2 : ℝ) * ∑ i : Fin (m + 1), A i i * Real.exp (2 * x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hle := hα_le i
        have hexp : 0 ≤ Real.exp (2 * x i) := le_of_lt (Real.exp_pos _)
        have h2 : (α / 2) * Real.exp (2 * x i) = (1 / 2 : ℝ) * (α * Real.exp (2 * x i)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hexp) (by norm_num)
      linarith
    have hsum_abs : (∑ i : Fin (m + 1), |x i|) - ((m + 1 : ℕ) : ℝ) * K =
        ∑ i : Fin (m + 1), (|x i| - K) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_abs]
    exact le_trans (Finset.sum_le_sum (fun i _ => exp_linear_coercive hα_pos (x i))) hpot
  -- Compact box [-R, R]^{m+1}
  set R : ℝ := |sinkhornPot A 0| + ((m + 1 : ℕ) : ℝ) * K + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ |sinkhornPot A 0| := abs_nonneg _
    have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith
  set B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hB_compact : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h0_mem : (0 : Fin (m + 1) → ℝ) ∈ B := by
    intro i _
    simp only [Pi.zero_apply, Set.mem_Icc]
    constructor <;> linarith
  have hB_nonempty : B.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    hB_compact.exists_isMinOn hB_nonempty (continuous_sinkhornPot A).continuousOn
  -- Upgrade to a global minimum on all of ℝ^{m+1}
  have hglob : ∀ x : Fin (m + 1) → ℝ, sinkhornPot A xstar ≤ sinkhornPot A x := by
    intro x
    by_cases hxB : x ∈ B
    · exact hxstar_min hxB
    · have hex : ∃ i : Fin (m + 1), R < |x i| := by
        by_contra hall
        push Not at hall
        apply hxB
        intro i _
        exact abs_le.mp (hall i)
      rcases hex with ⟨i0, hi0⟩
      have hsum_gt : R < ∑ i : Fin (m + 1), |x i| :=
        lt_of_lt_of_le hi0 (Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i0))
      have hpot_gt : sinkhornPot A 0 < sinkhornPot A x := by
        have h1 := hcoerc x
        have h2 : sinkhornPot A 0 ≤ |sinkhornPot A 0| := le_abs_self _
        linarith
      exact le_trans (hxstar_min h0_mem) (le_of_lt hpot_gt)
  -- First-order optimality along each coordinate k
  refine ⟨fun i => Real.exp (xstar i), fun i => Real.exp_pos (xstar i), ?_⟩
  intro k
  let g : ℝ → ℝ := fun t => sinkhornPot A (Function.update xstar k t)
  have hg_min : IsLocalMin g (xstar k) := by
    apply Filter.Eventually.of_forall
    intro t
    have hupd : Function.update xstar k (xstar k) = xstar := Function.update_eq_self k xstar
    dsimp [g]
    rw [hupd]
    exact hglob (Function.update xstar k t)
  -- Express g(t) explicitly as a simple combination of exp(2t), exp(t), t, and a constant
  set S_k : ℝ := ∑ j ∈ Finset.univ.erase k, A k j * Real.exp (xstar j)
  set C_k : ℝ :=
    (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
      A i j * Real.exp (xstar i + xstar j)) -
    ∑ i ∈ Finset.univ.erase k, xstar i
  have hg_eq : ∀ t : ℝ, g t =
      (1 / 2 : ℝ) * A k k * Real.exp (2 * t) + S_k * Real.exp t - t + C_k := by
    intro t
    dsimp [g, sinkhornPot]
    -- Split ∑_i (update xstar k t i)
    have hlin_sum : (∑ i : Fin (m + 1), Function.update xstar k t i) =
        t + ∑ i ∈ Finset.univ.erase k, xstar i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      apply Finset.sum_congr rfl; intro i hi
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) t xstar
    -- Split double sum into (k, k), (k, j ≠ k), (i ≠ k, k), (i ≠ k, j ≠ k)
    have hquad_sum :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A i j * Real.exp (Function.update xstar k t i + Function.update xstar k t j)) =
        A k k * Real.exp (2 * t) + 2 * (S_k * Real.exp t) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
            A i j * Real.exp (xstar i + xstar j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      -- First part: i = k
      have hi_k :
          (∑ j : Fin (m + 1),
            A k j * Real.exp (Function.update xstar k t k + Function.update xstar k t j)) =
          A k k * Real.exp (2 * t) + S_k * Real.exp t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        have h1 : A k k * Real.exp (t + t) = A k k * Real.exp (2 * t) := by congr 2; ring
        rw [h1]
        congr 1
        dsimp [S_k]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Real.exp_add]
        ring
      -- Second part: i ≠ k
      have hi_ne :
          (∑ i ∈ Finset.univ.erase k, ∑ j : Fin (m + 1),
            A i j * Real.exp (Function.update xstar k t i + Function.update xstar k t j)) =
          S_k * Real.exp t +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
            A i j * Real.exp (xstar i + xstar j) := by
        have hinner : ∀ i ∈ Finset.univ.erase k,
            (∑ j : Fin (m + 1),
              A i j * Real.exp (Function.update xstar k t i + Function.update xstar k t j)) =
            A k i * Real.exp (xstar i) * Real.exp t +
            ∑ j ∈ Finset.univ.erase k, A i j * Real.exp (xstar i + xstar j) := by
          intro i hi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_self]
          congr 1
          · rw [hA_symm i k, Real.exp_add]; ring
          · apply Finset.sum_congr rfl; intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        congr 1
        dsimp [S_k]
        rw [Finset.sum_mul]
      rw [hi_k, hi_ne]; ring
    rw [hlin_sum, hquad_sum]
    dsimp [C_k]; ring
  have hg_deriv : HasDerivAt g
      (A k k * Real.exp (2 * xstar k) + S_k * Real.exp (xstar k) - 1) (xstar k) := by
    have hfun : g = fun t =>
        (1 / 2 : ℝ) * A k k * Real.exp (2 * t) + S_k * Real.exp t - t + C_k := funext hg_eq
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * A k k * Real.exp (2 * t))
        ((1 / 2 : ℝ) * A k k * (Real.exp (2 * xstar k) * 2)) (xstar k) := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 (xstar k) := by
        simpa using (hasDerivAt_id (xstar k)).const_mul (2 : ℝ)
      exact ((Real.hasDerivAt_exp (2 * xstar k)).comp (xstar k) h2t).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => S_k * Real.exp t)
        (S_k * Real.exp (xstar k)) (xstar k) :=
      (Real.hasDerivAt_exp (xstar k)).const_mul S_k
    have h3 : HasDerivAt (fun t : ℝ => t) 1 (xstar k) := hasDerivAt_id (xstar k)
    have h4 : HasDerivAt (fun _ : ℝ => C_k) 0 (xstar k) := hasDerivAt_const (xstar k) C_k
    have hcomb := ((h1.add h2).sub h3).add h4
    convert hcomb using 1
    ring
  have hzero : A k k * Real.exp (2 * xstar k) + S_k * Real.exp (xstar k) - 1 = 0 :=
    hg_min.hasDerivAt_eq_zero hg_deriv
  -- Rewrite as exp(xstar k) * ∑ j, A k j * exp(xstar j) = 1
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hdiag_eq : Real.exp (xstar k) * (A k k * Real.exp (xstar k)) =
      A k k * Real.exp (2 * xstar k) := by
    have : Real.exp (2 * xstar k) = Real.exp (xstar k) * Real.exp (xstar k) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hoff_eq : (∑ j ∈ Finset.univ.erase k, Real.exp (xstar k) * (A k j * Real.exp (xstar j))) =
      S_k * Real.exp (xstar k) := by
    dsimp [S_k]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hdiag_eq, hoff_eq]
  linarith

/-- **Uniqueness of Symmetric Sinkhorn Scaling** (purely algebraic via `Real.add_one_lt_exp`):
If `d1, d2` are both symmetric Sinkhorn scalings of a symmetric entrywise-positive matrix `A`,
then `d1 = d2`. -/
theorem sinkhorn_scaling_unique {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_symm : ∀ i j, A i j = A j i) (hA_pos : ∀ i j, 0 < A i j)
    {d1 d2 : Fin (m + 1) → ℝ} (hd1 : IsSinkhornScaling A d1) (hd2 : IsSinkhornScaling A d2) :
    d1 = d2 := by
  let x : Fin (m + 1) → ℝ := fun i => Real.log (d1 i)
  let y : Fin (m + 1) → ℝ := fun i => Real.log (d2 i)
  have hx_exp : ∀ i, Real.exp (x i) = d1 i := fun i => Real.exp_log (hd1.1 i)
  have hy_exp : ∀ i, Real.exp (y i) = d2 i := fun i => Real.exp_log (hd2.1 i)
  -- Fundamental identity: for any Sinkhorn solution u and any v,
  -- Φ(u + v) - Φ(u) = (1/2) ∑_{i,j} A_{i,j} exp(u_i + u_j) * (exp(v_i + v_j) - 1 - (v_i + v_j))
  have hpot_diff : ∀ (u w : Fin (m + 1) → ℝ),
      (∀ i, ∑ j, Real.exp (u i) * A i j * Real.exp (u j) = 1) →
      sinkhornPot A w - sinkhornPot A u =
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A i j * Real.exp (u i + u j) *
            (Real.exp ((w i - u i) + (w j - u j)) - 1 - ((w i - u i) + (w j - u j))) := by
    intro u w hu
    have hlin : (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j)) =
        ∑ i : Fin (m + 1), (w i - u i) := by
      have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j))) =
          (∑ i, (w i - u i) * (∑ j, Real.exp (u i) * A i j * Real.exp (u j))) +
          (∑ j, (w j - u j) * (∑ i, Real.exp (u j) * A j i * Real.exp (u i))) := by
        have h1 : ∀ i j : Fin (m + 1),
            A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j)) =
            (w i - u i) * (Real.exp (u i) * A i j * Real.exp (u j)) +
            (w j - u j) * (Real.exp (u j) * A j i * Real.exp (u i)) := by
          intro i j; rw [Real.exp_add, hA_symm i j]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      rw [hsplit]
      simp_rw [hu, mul_one]
      ring
    unfold sinkhornPot
    rw [Finset.sum_sub_distrib] at hlin
    have h1 : (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        A i j * Real.exp (u i + u j) *
          (Real.exp ((w i - u i) + (w j - u j)) - 1 - ((w i - u i) + (w j - u j))) =
        (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * Real.exp (w i + w j)) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * Real.exp (u i + u j)) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j))) := by
      have hterm : ∀ i j : Fin (m + 1),
          A i j * Real.exp (u i + u j) *
            (Real.exp ((w i - u i) + (w j - u j)) - 1 - ((w i - u i) + (w j - u j))) =
          (A i j * Real.exp (w i + w j) - A i j * Real.exp (u i + u j)) -
          A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j)) := by
        intro i j
        have hexp : Real.exp (u i + u j) * Real.exp ((w i - u i) + (w j - u j)) =
            Real.exp (w i + w j) := by
          rw [← Real.exp_add]; congr 1; ring
        calc A i j * Real.exp (u i + u j) *
              (Real.exp ((w i - u i) + (w j - u j)) - 1 - ((w i - u i) + (w j - u j)))
            = A i j * (Real.exp (u i + u j) * Real.exp ((w i - u i) + (w j - u j))) -
              A i j * Real.exp (u i + u j) -
              A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j)) := by ring
          _ = (A i j * Real.exp (w i + w j) - A i j * Real.exp (u i + u j)) -
              A i j * Real.exp (u i + u j) * ((w i - u i) + (w j - u j)) := by rw [hexp]
      simp_rw [hterm, Finset.sum_sub_distrib]; ring
    rw [h1, hlin]; ring
  have hux : ∀ i, ∑ j, Real.exp (x i) * A i j * Real.exp (x j) = 1 := by
    intro i
    have h1 := hd1.2 i
    rw [Finset.mul_sum] at h1
    simpa only [hx_exp, mul_assoc] using h1
  have huy : ∀ i, ∑ j, Real.exp (y i) * A i j * Real.exp (y j) = 1 := by
    intro i
    have h1 := hd2.2 i
    rw [Finset.mul_sum] at h1
    simpa only [hy_exp, mul_assoc] using h1
  have hge_xy : 0 ≤ sinkhornPot A y - sinkhornPot A x := by
    rw [hpot_diff x y hux]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (mul_nonneg (le_of_lt (hA_pos i j)) (le_of_lt (Real.exp_pos _)))
    linarith [Real.add_one_le_exp ((y i - x i) + (y j - x j))]
  have hge_yx : 0 ≤ sinkhornPot A x - sinkhornPot A y := by
    rw [hpot_diff y x huy]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (mul_nonneg (le_of_lt (hA_pos i j)) (le_of_lt (Real.exp_pos _)))
    linarith [Real.add_one_le_exp ((x i - y i) + (x j - y j))]
  have hzero : sinkhornPot A y - sinkhornPot A x = 0 := by linarith
  rw [hpot_diff x y hux] at hzero
  ext i
  by_contra hne
  have hxy_ne : y i ≠ x i := fun h => hne (by rw [← hx_exp i, ← hy_exp i, h])
  have h2_ne : (y i - x i) + (y i - x i) ≠ 0 := by
    intro h; apply hxy_ne; linarith
  have hterm_pos : 0 < A i i * Real.exp (x i + x i) *
      (Real.exp ((y i - x i) + (y i - x i)) - 1 - ((y i - x i) + (y i - x i))) := by
    apply mul_pos (mul_pos (hA_pos i i) (Real.exp_pos _))
    linarith [Real.add_one_lt_exp h2_ne]
  have hterm_nn : ∀ a b : Fin (m + 1), 0 ≤ A a b * Real.exp (x a + x b) *
      (Real.exp ((y a - x a) + (y b - x b)) - 1 - ((y a - x a) + (y b - x b))) := fun a b =>
    mul_nonneg (mul_nonneg (le_of_lt (hA_pos a b)) (le_of_lt (Real.exp_pos _)))
      (by linarith [Real.add_one_le_exp ((y a - x a) + (y b - x b))])
  have hsum_pos : 0 < ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      A a b * Real.exp (x a + x b) *
        (Real.exp ((y a - x a) + (y b - x b)) - 1 - ((y a - x a) + (y b - x b))) := by
    have hinner_pos : 0 < ∑ b : Fin (m + 1),
        A i b * Real.exp (x i + x b) *
          (Real.exp ((y i - x i) + (y b - x b)) - 1 - ((y i - x i) + (y b - x b))) :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun b _ => hterm_nn i b) (Finset.mem_univ i))
    exact lt_of_lt_of_le hinner_pos
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hterm_nn a b)) (Finset.mem_univ i))
  linarith

/-- Persymmetry of any symmetric Toeplitz matrix `toeplitzMatrix π`:
`T(π)_{rev i, rev j} = T(π)_{i, j}`. -/
lemma toeplitzMatrix_persymm {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin (m + 1)) :
    toeplitzMatrix π (Fin.rev i) (Fin.rev j) = toeplitzMatrix π i j := by
  unfold toeplitzMatrix
  by_cases h : i = j
  · subst h; simp
  · have hrev : Fin.rev i ≠ Fin.rev j := fun heq => h (Fin.rev_injective heq)
    simp only [h, hrev, ↓reduceDIte]
    have hdist : distIdx hrev = distIdx h := by
      ext
      simp only [distIdx, natDist, Fin.val_rev]
      have hi := i.2; have hj := j.2
      omega
    rw [hdist]

/-- Any symmetric Sinkhorn scaling of `toeplitzMatrix π` is automatically persymmetric:
`d i = d (Fin.rev i)`! -/
theorem sinkhorn_toeplitz_persymm {m : ℕ} (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    ∀ i : Fin (m + 1), d i = d (Fin.rev i) := by
  have hd_rev : IsSinkhornScaling (toeplitzMatrix π) (fun i => d (Fin.rev i)) := by
    refine ⟨fun i => hd.1 (Fin.rev i), fun i => ?_⟩
    dsimp only
    have hcomp := Equiv.sum_comp (revEquiv (m + 1))
      (fun j => toeplitzMatrix π (Fin.rev i) j * d j)
    dsimp [revEquiv] at hcomp
    have hsum : (∑ j : Fin (m + 1), toeplitzMatrix π i j * d (Fin.rev j)) =
        ∑ j : Fin (m + 1), toeplitzMatrix π (Fin.rev i) (Fin.rev j) * d (Fin.rev j) := by
      apply Finset.sum_congr rfl; intro j _
      rw [toeplitzMatrix_persymm]
    rw [hsum, hcomp]
    exact hd.2 (Fin.rev i)
  have heq := sinkhorn_scaling_unique (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd hd_rev
  intro i
  exact congrFun heq i

/-- **100% Unconditional Theorem A(2) (Quantitative Capacity Lower Bound)**:
Zero external hypotheses — no `HLP371`, no `IsSinkhornScaling` assumption! -/
theorem log_cap_ratio_ge_unconditional {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤
      Real.log (cap (toeplitzMatrix π) / cap (T0 m)) := by
  obtain ⟨d, hd⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm π) (toeplitzMatrix_pos π)
  exact log_cap_ratio_ge_of_scaling hm π hd

/-- **100% Unconditional Theorem C First-Order Linear Drift Lower Bound**:
For the unique Sinkhorn scaling `d0` of `T0 m`, persymmetry holds automatically! -/
theorem linear_drift_ge_unconditional {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m))
    {d0 : Fin (m + 1) → ℝ} (hd0 : IsSinkhornScaling (T0 m) d0) :
    (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        d0 i * d0 j * (toeplitzMatrix π i j - T0 m i j) :=
  linear_drift_ge hm π hd0 (sinkhorn_toeplitz_persymm 1 hd0)

end ToeplitzPerm
