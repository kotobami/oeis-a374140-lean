import ToeplitzPerm.CapacityTheorem
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card

/-!
# Complete From-Scratch Proof of Hardy–Littlewood–Pólya Theorem 371 (`HLP371`)

We prove `hlp371_proved : ∀ m : ℕ, HLP371 m` completely from first principles (zero `sorry`,
zero custom axioms), eliminating the `HLP371` hypothesis from Theorems A(1), A(2), and B(3).

## Proof Strategy (L-shaped Hook Partition + Telescoping Layer-Cake)
1. **Discrete Riesz–Sobolev for finite sets (`discrete_riesz_card_le`)**:
   Given finite sets `A, B, S ⊆ ℤ` with `|A| = p ≤ q = |B|` and `|S| = s`, enumerate `A` and `B`
   in increasing order as `a : Fin p ↪o ℤ` and `b : Fin q ↪o ℤ`. Partition `Fin p × Fin q` into
   `p` L-shaped hooks `H_k` (`k < p`) via the fiber map `κ(i, j) = min(i.1, q - 1 - j.1)`.
   Along each hook `H_k`, `(i, j) ↦ a i - b (q - 1 - j)` is strictly increasing (hence injective),
   so at most `min s (p + q - 1 - 2 * k)` pairs in `H_k` land in `S`.
2. **Exact equality for spiral intervals (`spiralPrefix_riesz_card_eq`)**:
   For `spiralPrefix m p` and `spiralPrefix m q` (`1 ≤ p ≤ q ≤ m + 1`) and the symmetric interval
   `Icc (-r : ℤ) r` (size `2 * r + 1`), every hook achieves the exact bound
   `min (2 * r + 1) (p + q - 1 - 2 * k)`.
3. **Telescoping layer-cake decomposition**:
   Any `f, g : Fin (m + 1) → ℝ≥0` decompose as nonnegative combinations of `m + 1` level-set
   indicators whose sizes match `spiralPrefix m (p + 1)` with identical weights, and
   `M - genToeplitz x0 a π` decomposes into `m` symmetric `0-1` kernels of sizes `2 * r + 1`.
   Summing the indicator inequality proves `HLP371 m` unconditionally.
-/

open Finset BigOperators

namespace ToeplitzPerm

/-! ### 1. L-Shaped Hook Partition & Discrete Riesz–Sobolev Counting Bound -/

/-- Exact cardinality of the `k`-th L-shaped hook in `Fin p × Fin q` (`p ≤ q`). -/
private lemma hook_fiber_card {p q : ℕ} (hpq : p ≤ q) (k : Fin p) :
    ((Finset.univ : Finset (Fin p × Fin q)).filter
      (fun x => min x.1.1 (q - 1 - x.2.1) = k.1)).card = p + q - 1 - 2 * k.1 := by
  let S1 : Finset (Fin p × Fin q) :=
    (Finset.univ.filter (fun j : Fin q => j.1 ≤ q - 1 - k.1)).image (fun j => (k, j))
  let S2 : Finset (Fin p × Fin q) :=
    (Finset.univ.filter (fun i : Fin p => k.1 < i.1)).image (fun i => (i, ⟨q - 1 - k.1, by omega⟩))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨j, _, rfl⟩
    rcases hx2 with ⟨i, hi, heq⟩
    have h1 : i.1 = k.1 := congrArg (fun z : Fin p × Fin q => z.1.1) heq
    omega
  have hunion : ((Finset.univ : Finset (Fin p × Fin q)).filter
      (fun x => min x.1.1 (q - 1 - x.2.1) = k.1)) = S1 ∪ S2 := by
    ext ⟨i, j⟩
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hmin
      by_cases hi : i.1 = k.1
      · left
        refine ⟨j, by omega, Prod.ext (Fin.ext hi.symm) rfl⟩
      · right
        refine ⟨i, by omega, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩
    · rintro (⟨j', hj', heq⟩ | ⟨i', hi', heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        omega
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hk := k.2
        dsimp
        omega
  have hinj1 : Function.Injective (fun j : Fin q => (k, j)) := fun _ _ h => (Prod.mk.inj h).2
  have hinj2 : Function.Injective (fun i : Fin p => (i, (⟨q - 1 - k.1, by omega⟩ : Fin q))) :=
    fun _ _ h => (Prod.mk.inj h).1
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  have hc1 : (Finset.univ.filter (fun j : Fin q => j.1 ≤ q - 1 - k.1)).card = q - k.1 := by
    have himg : (Finset.univ.filter (fun j : Fin q => j.1 ≤ q - 1 - k.1)).image Fin.val =
        Finset.range (q - k.1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hc2 : (Finset.univ.filter (fun i : Fin p => k.1 < i.1)).card = p - 1 - k.1 := by
    have himg : (Finset.univ.filter (fun i : Fin p => k.1 < i.1)).image (fun i : Fin p => i.1 - (k.1 + 1)) =
        Finset.range (p - 1 - k.1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hx; exact ⟨⟨x + k.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    have hinj : Set.InjOn (fun i : Fin p => i.1 - (k.1 + 1))
        ((Finset.univ.filter (fun i : Fin p => k.1 < i.1)) : Set (Fin p)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp at hab
      exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  rw [hc1, hc2]
  have hk := k.2
  omega

/-- Along any single hook `H_k`, the map `(i, j) ↦ a i - b (q - 1 - j)` is injective. -/
private lemma hook_diff_injOn {p q : ℕ} (_hpq : p ≤ q) (a : Fin p ↪o ℤ) (b : Fin q ↪o ℤ) (k : Fin p) :
    Set.InjOn (fun x : Fin p × Fin q => a x.1 - b ⟨q - 1 - x.2.1, by omega⟩)
      (((Finset.univ : Finset (Fin p × Fin q)).filter
        (fun x => min x.1.1 (q - 1 - x.2.1) = k.1)) : Set (Fin p × Fin q)) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  -- On H_k, any two points are componentwise comparable: (i₁ ≤ i₂ ∧ j₁ ≤ j₂) ∨ (i₂ ≤ i₁ ∧ j₂ ≤ j₁)
  have hcomp : (i₁.1 ≤ i₂.1 ∧ j₁.1 ≤ j₂.1) ∨ (i₂.1 ≤ i₁.1 ∧ j₂.1 ≤ j₁.1) := by omega
  have hstrict : ∀ (u₁ u₂ : Fin p) (v₁ v₂ : Fin q),
      u₁.1 ≤ u₂.1 → v₁.1 ≤ v₂.1 →
      a u₁ - b ⟨q - 1 - v₁.1, by omega⟩ = a u₂ - b ⟨q - 1 - v₂.1, by omega⟩ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv h
    have ha : a u₁ ≤ a u₂ := a.monotone hu
    have hb : b ⟨q - 1 - v₂.1, by omega⟩ ≤ b ⟨q - 1 - v₁.1, by omega⟩ :=
      b.monotone (show (⟨q - 1 - v₂.1, by omega⟩ : Fin q) ≤ ⟨q - 1 - v₁.1, by omega⟩ by
        show q - 1 - v₂.1 ≤ q - 1 - v₁.1; omega)
    have ha_eq : a u₁ = a u₂ := by linarith
    have hb_eq : b ⟨q - 1 - v₂.1, by omega⟩ = b ⟨q - 1 - v₁.1, by omega⟩ := by linarith
    have hu_eq : u₁ = u₂ := a.injective ha_eq
    have hv_fin : (⟨q - 1 - v₂.1, by omega⟩ : Fin q) = ⟨q - 1 - v₁.1, by omega⟩ :=
      b.injective hb_eq
    have hv_val := congrArg Fin.val hv_fin
    dsimp at hv_val
    exact ⟨hu_eq, Fin.ext (by omega)⟩
  rcases hcomp with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rcases hstrict i₁ i₂ j₁ j₂ hi hj heq with ⟨rfl, rfl⟩; rfl
  · rcases hstrict i₂ i₁ j₂ j₁ hi hj heq.symm with ⟨rfl, rfl⟩; rfl

/-- Discrete Riesz–Sobolev upper bound for finite integer sets `A, B, S ⊆ ℤ` with `|A| ≤ |B|`:
`#{(x, y) ∈ A × B : x - y ∈ S} ≤ ∑_{k < |A|} min |S| (|A| + |B| - 1 - 2k)`. -/
theorem discrete_riesz_card_le (A B S : Finset ℤ) (hAB : A.card ≤ B.card) :
    ((A ×ˢ B).filter (fun xy => xy.1 - xy.2 ∈ S)).card ≤
      ∑ k : Fin A.card, min S.card (A.card + B.card - 1 - 2 * k.1) := by
  set p := A.card
  set q := B.card
  let a : Fin p ↪o ℤ := A.orderEmbOfFin rfl
  let b : Fin q ↪o ℤ := B.orderEmbOfFin rfl
  let Φ : Fin p × Fin q → ℤ × ℤ := fun x => (a x.1, b ⟨q - 1 - x.2.1, by omega⟩)
  let E : Finset (Fin p × Fin q) :=
    Finset.univ.filter (fun x => a x.1 - b ⟨q - 1 - x.2.1, by omega⟩ ∈ S)
  -- Bijection between E and (A ×ˢ B).filter (x - y ∈ S)
  have hcard_eq : ((A ×ˢ B).filter (fun xy => xy.1 - xy.2 ∈ S)).card = E.card := by
    symm
    refine Finset.card_bij (fun x _ => Φ x) ?_ ?_ ?_
    · intro x hx
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Φ, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.orderEmbOfFin_mem A rfl x.1,
        Finset.orderEmbOfFin_mem B rfl ⟨q - 1 - x.2.1, by omega⟩⟩, hx⟩
    · intro x₁ _ x₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hi : x₁.1 = x₂.1 := a.injective h1
      have hj_fin : (⟨q - 1 - x₁.2.1, by omega⟩ : Fin q) = ⟨q - 1 - x₂.2.1, by omega⟩ :=
        b.injective h2
      have hj_val := congrArg Fin.val hj_fin
      dsimp at hj_val
      exact Prod.ext hi (Fin.ext (by omega))
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      rcases hxy with ⟨⟨hxA, hyB⟩, hsub⟩
      have hx_mem : x ∈ Set.range a := by
        rw [Finset.range_orderEmbOfFin]; exact hxA
      have hy_mem : y ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]; exact hyB
      rcases hx_mem with ⟨i, rfl⟩
      rcases hy_mem with ⟨j', rfl⟩
      let j : Fin q := ⟨q - 1 - j'.1, by omega⟩
      have hj_eq : (⟨q - 1 - j.1, by omega⟩ : Fin q) = j' := by
        ext; dsimp [j]; omega
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hj_eq]
        exact hsub
      · simp only [Φ, hj_eq]
  rw [hcard_eq]
  -- Partition E by hook index κ(i, j) = min i.1 (q - 1 - j.1)
  let κ : Fin p × Fin q → Fin p := fun x => ⟨min x.1.1 (q - 1 - x.2.1), by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro k _
  set Fk := E.filter (fun x => κ x = k)
  set Hk := (Finset.univ : Finset (Fin p × Fin q)).filter (fun x => min x.1.1 (q - 1 - x.2.1) = k.1)
  have hsub : Fk ⊆ Hk := by
    intro x hx
    simp only [Fk, Hk, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact congrArg Fin.val hx.2
  apply le_min
  · -- Fk.card ≤ S.card via injectivity of (i, j) ↦ a i - b (q - 1 - j) on Hk
    let fdiff : Fin p × Fin q → ℤ := fun x => a x.1 - b ⟨q - 1 - x.2.1, by omega⟩
    have hinj : Set.InjOn fdiff (Fk : Set (Fin p × Fin q)) :=
      (hook_diff_injOn hAB a b k).mono (Finset.coe_subset.mpr hsub)
    have himg : Fk.image fdiff ⊆ S := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      simp only [Fk, E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx.1
    calc Fk.card = (Fk.image fdiff).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card himg
  · -- Fk.card ≤ Hk.card = p + q - 1 - 2 * k.1
    rw [← hook_fiber_card hAB k]
    exact Finset.card_le_card hsub

/-! ### 2. Exact Equality for Spiral Intervals & Symmetric Distance Intervals -/

/-- The first `p` indices in `spiralPerm m` (`0 ≤ p ≤ m + 1`). -/
def spiralPrefix (m p : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i : Fin (m + 1) => ((spiralPerm m).symm i).1 < p)

lemma spiralPrefix_card {m p : ℕ} (hp : p ≤ m + 1) : (spiralPrefix m p).card = p := by
  unfold spiralPrefix
  have hbij : (Finset.univ.filter (fun i : Fin (m + 1) => ((spiralPerm m).symm i).1 < p)).card =
      (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < p)).card := by
    refine Finset.card_bij (fun i _ => (spiralPerm m).symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ h; exact (spiralPerm m).symm.injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨spiralPerm m t, by simp [ht], by simp⟩
  rw [hbij]
  have himg : (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < p)).image Fin.val =
      Finset.range p := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Explicit interval characterization of `spiralPrefix m p` for `1 ≤ p ≤ m + 1`. -/
lemma mem_spiralPrefix_iff {m p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ m + 1) (i : Fin (m + 1)) :
    i ∈ spiralPrefix m p ↔ m / 2 - (p - 1) / 2 ≤ i.1 ∧ i.1 ≤ m / 2 + p / 2 := by
  unfold spiralPrefix spiralPerm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_symm_mk]
  split_ifs <;> omega

/-- Exact count of pairs `(i, j)` in `spiralPrefix m p × spiralPrefix m q` with `|i - j| ≤ r`
when `1 ≤ p ≤ q ≤ m + 1`: equals the discrete Riesz–Sobolev upper bound! -/
lemma spiralPrefix_riesz_card_eq {m p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) (hqm : q ≤ m + 1) (r : ℕ) :
    ((spiralPrefix m p ×ˢ spiralPrefix m q).filter
      (fun ij => natDist ij.1.1 ij.2.1 ≤ r)).card =
      ∑ k : Fin p, min (2 * r + 1) (p + q - 1 - 2 * k.1) := by
  let Lp : ℕ := m / 2 - (p - 1) / 2
  let Lq : ℕ := m / 2 - (q - 1) / 2
  have hLp_hi : Lp + p ≤ m + 1 := by omega
  have hLq_hi : Lq + q ≤ m + 1 := by omega
  -- Reindex spiralPrefix m p × spiralPrefix m q by Fin p × Fin q (with second coord reversed)
  let E : Finset (Fin p × Fin q) :=
    Finset.univ.filter (fun x =>
      natDist (Lp + x.1.1) (Lq + (q - 1 - x.2.1)) ≤ r)
  have hcard_eq : ((spiralPrefix m p ×ˢ spiralPrefix m q).filter
      (fun ij => natDist ij.1.1 ij.2.1 ≤ r)).card = E.card := by
    symm
    refine Finset.card_bij
      (fun x _ => (⟨Lp + x.1.1, by omega⟩, ⟨Lq + (q - 1 - x.2.1), by omega⟩)) ?_ ?_ ?_
    · intro x hx
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(mem_spiralPrefix_iff (p := p) hp1 (by omega) _).mpr ?_,
        (mem_spiralPrefix_iff (p := q) (by omega) hqm _).mpr ?_⟩, hx⟩
      · dsimp [Lp]; have := x.1.2; omega
      · dsimp [Lq]; have := x.2.2; omega
    · intro x₁ _ x₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2
      dsimp at v1 v2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product] at hij
      rcases hij with ⟨⟨hiM, hjM⟩, hdist⟩
      obtain ⟨hi1, hi2⟩ := (mem_spiralPrefix_iff (p := p) hp1 (by omega) i).mp hiM
      obtain ⟨hj1, hj2⟩ := (mem_spiralPrefix_iff (p := q) (by omega) hqm j).mp hjM
      let x : Fin p × Fin q := (⟨i.1 - Lp, by dsimp [Lp]; omega⟩, ⟨q - 1 - (j.1 - Lq), by dsimp [Lq]; omega⟩)
      refine ⟨x, ?_, ?_⟩
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : Lp + x.1.1 = i.1 := by dsimp [x, Lp]; omega
        have h2 : Lq + (q - 1 - x.2.1) = j.1 := by dsimp [x, Lq]; omega
        rw [h1, h2]; exact hdist
      · ext <;> dsimp [x, Lp, Lq] <;> omega
  rw [hcard_eq]
  -- Partition E by hook index κ(i, j) = min i.1 (q - 1 - j.1)
  let κ : Fin p × Fin q → Fin p := fun x => ⟨min x.1.1 (q - 1 - x.2.1), by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro k _
  -- On hook k, the integer value (Lp + i) - (Lq + q - 1 - j) = (Lp - Lq - q + 1) + (i + j)
  -- sweeps bijectively over the consecutive interval [a_k, b_k] of length L_k = p + q - 1 - 2*k
  -- with a_k + b_k ∈ {-1, 0, 1}.
  set shift : ℤ := (Lp : ℤ) - (Lq : ℤ) - (q : ℤ) + 1
  set ak : ℤ := shift + (k.1 : ℤ)
  set bk : ℤ := shift + ((p + q - 2 - k.1 : ℕ) : ℤ)
  have hmid : -1 ≤ ak + bk ∧ ak + bk ≤ 1 := by
    have hk := k.2
    have h2 : ((p + q - 2 - k.1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 2 - (k.1 : ℤ) := by omega
    have hLpZ : (Lp : ℤ) = (m / 2 : ℕ) - ((p - 1) / 2 : ℕ) := by dsimp [Lp]; omega
    have hLqZ : (Lq : ℤ) = (m / 2 : ℕ) - ((q - 1) / 2 : ℕ) := by dsimp [Lq]; omega
    dsimp [ak, bk, shift]
    omega
  -- Biject the k-th fiber with Icc (max ak (-r)) (min bk r)
  set lo : ℤ := max ak (-(r : ℤ))
  set hi : ℤ := min bk (r : ℤ)
  have hbij_int : (E.filter (fun x => κ x = k)).card = (Finset.Icc lo hi).card := by
    refine Finset.card_bij
      (fun x _ => ((Lp + x.1.1 : ℕ) : ℤ) - ((Lq + (q - 1 - x.2.1) : ℕ) : ℤ)) ?_ ?_ ?_
    · intro x hx
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hd, hκ⟩
      have hκv : min x.1.1 (q - 1 - x.2.1) = k.1 := congrArg Fin.val hκ
      have hk := k.2
      simp only [Finset.mem_Icc, lo, hi, ak, bk, shift, max_le_iff, le_min_iff]
      unfold natDist at hd
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hκ₁ : min x₁.1.1 (q - 1 - x₁.2.1) = k.1 := congrArg Fin.val hx₁.2
      have hκ₂ : min x₂.1.1 (q - 1 - x₂.2.1) = k.1 := congrArg Fin.val hx₂.2
      have hsum : x₁.1.1 + x₁.2.1 = x₂.1.1 + x₂.2.1 := by omega
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro z hz
      simp only [Finset.mem_Icc, lo, hi, ak, bk, shift, max_le_iff, le_min_iff] at hz
      have hk := k.2
      set s : ℕ := (z - shift).toNat
      have hs_eq : (s : ℤ) = z - shift := by omega
      have hs_lo : k.1 ≤ s := by omega
      have hs_hi : s ≤ p + q - 2 - k.1 := by omega
      by_cases hle : s ≤ q - 1
      · refine ⟨(k, ⟨s - k.1, by omega⟩), ?_, ?_⟩
        · simp only [E, κ, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          refine ⟨?_, by omega⟩
          unfold natDist; omega
        · simp only [Nat.cast_add]; omega
      · refine ⟨(⟨s - (q - 1 - k.1), by omega⟩, ⟨q - 1 - k.1, by omega⟩), ?_, ?_⟩
        · simp only [E, κ, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          refine ⟨?_, by omega⟩
          unfold natDist; omega
        · simp only [Nat.cast_add]; omega
  rw [hbij_int, Int.card_Icc]
  have hk := k.2
  dsimp [lo, hi, ak, bk, shift]
  omega

/-- Indicator-level HLP 371 inequality on `Fin (m + 1)`:
for any `A, B : Finset (Fin (m + 1))`, any `r ≤ m`, and any `π : Equiv.Perm (Fin m)`,
the number of pairs `(i, j) ∈ A × B` whose distance `d = |i - j|` satisfies `d = 0 ∨ (π (d - 1)).1 < r`
is at most the corresponding count for `spiralPrefix m A.card × spiralPrefix m B.card` with `π = 1`. -/
theorem hlp_indicator {m : ℕ} (A B : Finset (Fin (m + 1))) (r : ℕ) (π : Equiv.Perm (Fin m)) :
    ((A ×ˢ B).filter (fun ij =>
      if h : ij.1 = ij.2 then True else (π (distIdx h)).1 < r)).card ≤
    ((spiralPrefix m A.card ×ˢ spiralPrefix m B.card).filter (fun ij =>
      natDist ij.1.1 ij.2.1 ≤ r)).card := by
  by_cases hA0 : A.card = 0
  · simp [Finset.card_eq_zero.mp hA0]
  by_cases hB0 : B.card = 0
  · simp [Finset.card_eq_zero.mp hB0]
  have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
  have hB1 : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
  have hAm : A.card ≤ m + 1 := by
    calc A.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ A
      _ = m + 1 := Fintype.card_fin (m + 1)
  have hBm : B.card ≤ m + 1 := by
    calc B.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ B
      _ = m + 1 := Fintype.card_fin (m + 1)
  -- Build the symmetric integer difference set S ⊆ ℤ of size ≤ 2 * r + 1
  let D : Finset (Fin m) := Finset.univ.filter (fun d : Fin m => (π d).1 < r)
  have hD_card : D.card ≤ r := by
    have hbij : D.card = (Finset.univ.filter (fun y : Fin m => y.1 < r)).card := by
      refine Finset.card_bij (fun d _ => π d) ?_ ?_ ?_
      · intro d hd; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd
      · intro a _ b _ h; exact π.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨π.symm y, by simp [D, hy], by simp⟩
    rw [hbij]
    have himg : (Finset.univ.filter (fun y : Fin m => y.1 < r)).image Fin.val ⊆ Finset.range r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_range.mpr hy
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact le_trans (Finset.card_le_card himg) (by rw [Finset.card_range])
  let S : Finset ℤ :=
    {0} ∪ D.image (fun d => (d.1 + 1 : ℤ)) ∪ D.image (fun d => -((d.1 + 1 : ℤ)))
  have hS_card : S.card ≤ 2 * r + 1 := by
    calc S.card
        ≤ ({0} ∪ D.image (fun d => (d.1 + 1 : ℤ))).card +
            (D.image (fun d => -((d.1 + 1 : ℤ)))).card := Finset.card_union_le _ _
      _ ≤ ({0} : Finset ℤ).card + (D.image (fun d => (d.1 + 1 : ℤ))).card +
            (D.image (fun d => -((d.1 + 1 : ℤ)))).card := by
            linarith [Finset.card_union_le ({0} : Finset ℤ) (D.image (fun d => (d.1 + 1 : ℤ)))]
      _ ≤ 1 + D.card + D.card := by
            have h1 := Finset.card_image_le (s := D) (f := fun d => (d.1 + 1 : ℤ))
            have h2 := Finset.card_image_le (s := D) (f := fun d => -((d.1 + 1 : ℤ)))
            simp only [Finset.card_singleton]
            omega
      _ ≤ 2 * r + 1 := by omega
  -- Map A, B into Finset ℤ
  let AZ : Finset ℤ := A.image (fun i : Fin (m + 1) => (i.1 : ℤ))
  let BZ : Finset ℤ := B.image (fun j : Fin (m + 1) => (j.1 : ℤ))
  have hAZ_card : AZ.card = A.card := Finset.card_image_of_injective A (fun _ _ h => Fin.ext (by omega))
  have hBZ_card : BZ.card = B.card := Finset.card_image_of_injective B (fun _ _ h => Fin.ext (by omega))
  -- Show the filtered card on A ×ˢ B equals the filtered card on AZ ×ˢ BZ with S
  have hlhs_le : ((A ×ˢ B).filter (fun ij =>
      if h : ij.1 = ij.2 then True else (π (distIdx h)).1 < r)).card ≤
      ((AZ ×ˢ BZ).filter (fun xy => xy.1 - xy.2 ∈ S)).card := by
    refine Finset.card_le_card_of_injOn (fun ij => ((ij.1.1 : ℤ), (ij.2.1 : ℤ))) ?_ ?_
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hij ⊢
      rcases hij with ⟨⟨hiA, hjB⟩, hcond⟩
      refine ⟨⟨Finset.mem_image_of_mem _ hiA, Finset.mem_image_of_mem _ hjB⟩, ?_⟩
      by_cases h : i = j
      · subst h
        simp only [sub_self, S, Finset.mem_union, Finset.mem_singleton, true_or]
      · simp only [h, ↓reduceDIte] at hcond
        have hd_mem : distIdx h ∈ D := by
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcond
        have hval_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne h
        have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne hval_ne
        simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · right
          refine ⟨distIdx h, hd_mem, ?_⟩
          simp only [distIdx, natDist]; omega
        · left; right
          refine ⟨distIdx h, hd_mem, ?_⟩
          simp only [distIdx, natDist]; omega
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  -- Now compare via discrete_riesz_card_le (case split on A.card ≤ B.card vs B.card ≤ A.card)
  by_cases hAB : A.card ≤ B.card
  · rw [spiralPrefix_riesz_card_eq hA1 hAB hBm r]
    calc ((A ×ˢ B).filter _).card
        ≤ ((AZ ×ˢ BZ).filter (fun xy => xy.1 - xy.2 ∈ S)).card := hlhs_le
      _ ≤ ∑ k : Fin AZ.card, min S.card (AZ.card + BZ.card - 1 - 2 * k.1) :=
          discrete_riesz_card_le AZ BZ S (by omega)
      _ = ∑ k : Fin A.card, min S.card (A.card + B.card - 1 - 2 * k.1) := by
          refine Fintype.sum_equiv (finCongr hAZ_card) _ _ (fun k => ?_)
          simp only [finCongr_apply, Fin.val_cast, hAZ_card, hBZ_card]
      _ ≤ ∑ k : Fin A.card, min (2 * r + 1) (A.card + B.card - 1 - 2 * k.1) := by
          apply Finset.sum_le_sum; intro k _; exact min_le_min_right _ hS_card
  · have hBA : B.card ≤ A.card := by omega
    -- Swap A and B (S is symmetric: x - y ∈ S ↔ y - x ∈ S)
    have hS_neg : ∀ z : ℤ, z ∈ S ↔ -z ∈ S := by
      intro z
      simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ((rfl | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
        · left; left; simp
        · right; exact ⟨d, hd, rfl⟩
        · left; right; exact ⟨d, hd, by ring⟩
      · rintro ((h0 | ⟨d, hd, h1⟩) | ⟨d, hd, h2⟩)
        · left; left; omega
        · right; exact ⟨d, hd, by omega⟩
        · left; right; exact ⟨d, hd, by omega⟩
    have hswap_lhs : ((AZ ×ˢ BZ).filter (fun xy => xy.1 - xy.2 ∈ S)).card =
        ((BZ ×ˢ AZ).filter (fun yx => yx.1 - yx.2 ∈ S)).card := by
      refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter, Finset.mem_product] at hxy ⊢
        refine ⟨⟨hxy.1.2, hxy.1.1⟩, ?_⟩
        have : y - x = -(x - y) := by ring
        rw [this]; exact (hS_neg _).mp hxy.2
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨y, x⟩ hyx
        simp only [Finset.mem_filter, Finset.mem_product] at hyx
        refine ⟨(x, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hyx.1.2, hyx.1.1⟩, ?_⟩
        have : x - y = -(y - x) := by ring
        rw [this]; exact (hS_neg _).mp hyx.2
    have hswap_rhs : ((spiralPrefix m A.card ×ˢ spiralPrefix m B.card).filter
          (fun ij => natDist ij.1.1 ij.2.1 ≤ r)).card =
        ((spiralPrefix m B.card ×ˢ spiralPrefix m A.card).filter
          (fun ji => natDist ji.1.1 ji.2.1 ≤ r)).card := by
      refine Finset.card_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_
      · rintro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_product] at hij ⊢
        exact ⟨⟨hij.1.2, hij.1.1⟩, by rw [natDist_comm]; exact hij.2⟩
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨j, i⟩ hji
        simp only [Finset.mem_filter, Finset.mem_product] at hji
        exact ⟨(i, j), by simp [hji.1.1, hji.1.2, natDist_comm, hji.2], rfl⟩
    rw [hswap_rhs, spiralPrefix_riesz_card_eq hB1 hBA hAm r]
    calc ((A ×ˢ B).filter _).card
        ≤ ((AZ ×ˢ BZ).filter (fun xy => xy.1 - xy.2 ∈ S)).card := hlhs_le
      _ = ((BZ ×ˢ AZ).filter (fun yx => yx.1 - yx.2 ∈ S)).card := hswap_lhs
      _ ≤ ∑ k : Fin BZ.card, min S.card (BZ.card + AZ.card - 1 - 2 * k.1) :=
          discrete_riesz_card_le BZ AZ S (by omega)
      _ = ∑ k : Fin B.card, min S.card (B.card + A.card - 1 - 2 * k.1) := by
          refine Fintype.sum_equiv (finCongr hBZ_card) _ _ (fun k => ?_)
          simp only [finCongr_apply, Fin.val_cast, hAZ_card, hBZ_card]
      _ ≤ ∑ k : Fin B.card, min (2 * r + 1) (B.card + A.card - 1 - 2 * k.1) := by
          apply Finset.sum_le_sum; intro k _; exact min_le_min_right _ hS_card

/-! ### 3. Telescoping Layer-Cake Decomposition & Proof of `HLP371` -/

/-- Layer-cake step weights for a nonnegative vector `f : Fin (m + 1) → ℝ`:
`c_p = f↓(p) - f↓(p + 1)` for `p < m`, and `c_m = f↓(m)`. -/
private noncomputable def layerWeight {m : ℕ} (f : Fin (m + 1) → ℝ) (p : Fin (m + 1)) : ℝ :=
  if h : p.1 + 1 < m + 1 then
    f (Tuple.sortDesc f p) - f (Tuple.sortDesc f ⟨p.1 + 1, h⟩)
  else
    f (Tuple.sortDesc f p)

private lemma layerWeight_nonneg {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : ∀ i, 0 ≤ f i)
    (p : Fin (m + 1)) : 0 ≤ layerWeight f p := by
  unfold layerWeight
  split_ifs with h
  · have hanti := Tuple.antitone_sortDesc f
    have hle : (p : Fin (m + 1)) ≤ ⟨p.1 + 1, h⟩ := by show p.1 ≤ p.1 + 1; omega
    have h1 := hanti hle
    simp only [Function.comp_apply] at h1
    linarith
  · exact hf _

/-- Exact telescoping identity: for any `t : Fin (m + 1)`,
`f (Tuple.sortDesc f t) = ∑ p, if t.1 ≤ p.1 then layerWeight f p else 0`. -/
private lemma layer_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) (t : Fin (m + 1)) :
    f (Tuple.sortDesc f t) =
      ∑ p : Fin (m + 1), if t.1 ≤ p.1 then layerWeight f p else 0 := by
  have hind : ∀ d : ℕ, ∀ s : Fin (m + 1), s.1 + d = m →
      f (Tuple.sortDesc f s) = ∑ p : Fin (m + 1), if s.1 ≤ p.1 then layerWeight f p else 0 := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have hsm : s.1 = m := by omega
      have huniq : ∀ p : Fin (m + 1), s.1 ≤ p.1 ↔ p = s := by
        intro p; constructor
        · intro hp; exact Fin.ext (by have := p.2; omega)
        · rintro rfl; exact le_rfl
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ s (layerWeight f)]
      simp only [Finset.mem_univ, ↓reduceIte, layerWeight]
      have hnot : ¬ s.1 + 1 < m + 1 := by omega
      simp [hnot]
    | succ r ihr =>
      intro s hs
      have hs1_lt : s.1 + 1 < m + 1 := by omega
      let s' : Fin (m + 1) := ⟨s.1 + 1, hs1_lt⟩
      have hih := ihr s' (by dsimp [s']; omega)
      have hsplit : (∑ p : Fin (m + 1), if s.1 ≤ p.1 then layerWeight f p else 0) =
          layerWeight f s + ∑ p : Fin (m + 1), if s'.1 ≤ p.1 then layerWeight f p else 0 := by
        have hterm : ∀ p : Fin (m + 1),
            (if s.1 ≤ p.1 then layerWeight f p else 0) =
            (if p = s then layerWeight f p else 0) +
            (if s'.1 ≤ p.1 then layerWeight f p else 0) := by
          intro p
          by_cases heq : p = s
          · subst heq
            have hnot : ¬ s'.1 ≤ p.1 := by dsimp [s']; omega
            simp [hnot]
          · have hne : p.1 ≠ s.1 := fun h => heq (Fin.ext h)
            have hiff : s.1 ≤ p.1 ↔ s'.1 ≤ p.1 := by dsimp [s']; omega
            simp [heq, hiff]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ s (layerWeight f)]
        simp
      rw [hsplit, ← hih]
      unfold layerWeight
      simp only [hs1_lt, ↓reduceDIte, s']
      ring
  exact hind (m - t.1) t (by have := t.2; omega)

/-- The `p`-th level set of `f`: the top `p + 1` indices in `Tuple.sortDesc f`. -/
private noncomputable def levelSet {m : ℕ} (f : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i : Fin (m + 1) => ((Tuple.sortDesc f).symm i).1 ≤ p.1)

private lemma levelSet_card {m : ℕ} (f : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    (levelSet f p).card = p.1 + 1 := by
  unfold levelSet
  have hbij : (Finset.univ.filter (fun i : Fin (m + 1) => ((Tuple.sortDesc f).symm i).1 ≤ p.1)).card =
      (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < p.1 + 1)).card := by
    refine Finset.card_bij (fun i _ => (Tuple.sortDesc f).symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro a _ b _ h; exact (Tuple.sortDesc f).symm.injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨Tuple.sortDesc f t, by simp; omega, by simp⟩
  rw [hbij]
  have himg : (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < p.1 + 1)).image Fin.val =
      Finset.range (p.1 + 1) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; exact ⟨⟨x, by have := p.2; omega⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma layer_decomp_f {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    f i = ∑ p : Fin (m + 1), layerWeight f p * (if i ∈ levelSet f p then 1 else 0) := by
  have h := layer_telescope f ((Tuple.sortDesc f).symm i)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  apply Finset.sum_congr rfl; intro p _
  unfold levelSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> ring

private lemma layer_decomp_spiralRearr {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    spiralRearr f i =
      ∑ p : Fin (m + 1), layerWeight f p * (if i ∈ spiralPrefix m (p.1 + 1) then 1 else 0) := by
  unfold spiralRearr
  rw [layer_telescope f ((spiralPerm m).symm i)]
  apply Finset.sum_congr rfl; intro p _
  unfold spiralPrefix
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : ((spiralPerm m).symm i).1 ≤ p.1 ↔ ((spiralPerm m).symm i).1 < p.1 + 1 := by omega
  simp only [hiff]
  split_ifs <;> ring

/-- Helper lemma: expanding a bilinear sum of layer-cake decompositions into a triple sum
weighted by filtered product cardinalities. -/
private lemma bilinear_layer_expand {n m : ℕ}
    (cf cg : Fin n → ℝ) (cw : Fin m → ℝ)
    (A B : Fin n → Finset (Fin n))
    (P : Fin m → Fin n → Fin n → Prop) [∀ r i j, Decidable (P r i j)] :
    (∑ i : Fin n, ∑ j : Fin n,
      (∑ p : Fin n, cf p * (if i ∈ A p then (1 : ℝ) else 0)) *
      (∑ r : Fin m, cw r * (if P r i j then (1 : ℝ) else 0)) *
      (∑ q : Fin n, cg q * (if j ∈ B q then (1 : ℝ) else 0))) =
    ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin m,
      (cf p * cg q * cw r) * (((A p ×ˢ B q).filter (fun ij => P r ij.1 ij.2)).card : ℝ) := by
  have hterm : ∀ i j : Fin n,
      (∑ p : Fin n, cf p * (if i ∈ A p then (1 : ℝ) else 0)) *
      (∑ r : Fin m, cw r * (if P r i j then (1 : ℝ) else 0)) *
      (∑ q : Fin n, cg q * (if j ∈ B q then (1 : ℝ) else 0)) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin m,
        (cf p * cg q * cw r) * (if (i ∈ A p ∧ j ∈ B q) ∧ P r i j then (1 : ℝ) else 0) := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    by_cases hi : i ∈ A p <;> by_cases hj : j ∈ B q <;> by_cases hp : P r i j <;>
      simp [hi, hj, hp] <;> ring
  simp_rw [hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

/-- **Main Theorem (Hardy–Littlewood–Pólya Theorem 371, completely proved from scratch)**:
For every `m : ℕ`, `HLP371 m` holds unconditionally with zero external hypotheses! -/
theorem hlp371_proved (m : ℕ) : HLP371 m := by
  intro x0 a hx0 ha0 ha_mono π f g hf hg
  cases m with
  | zero =>
    have hfin1 : ∀ x : Fin 1, x = 0 := fun x => Fin.ext (by have := x.2; omega)
    have hsp : spiralRearr f 0 = f 0 := by
      unfold spiralRearr
      rw [hfin1 (Tuple.sortDesc f ((spiralPerm 0).symm 0))]
    have hsg : spiralRearr g 0 = g 0 := by
      unfold spiralRearr
      rw [hfin1 (Tuple.sortDesc g ((spiralPerm 0).symm 0))]
    simp [genToeplitz, hsp, hsg]
  | succ k =>
    let M : ℝ := a ⟨k, Nat.lt_succ_self k⟩
    have hsum_f : ∑ i : Fin (k + 2), spiralRearr f i = ∑ i : Fin (k + 2), f i :=
      Equiv.sum_comp (spiralRearrPerm f) f
    have hsum_g : ∑ j : Fin (k + 2), spiralRearr g j = ∑ j : Fin (k + 2), g j :=
      Equiv.sum_comp (spiralRearrPerm g) g
    suffices hK :
        ∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          f i * (M - genToeplitz x0 a π i j) * g j ≤
        ∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          spiralRearr f i * (M - genToeplitz x0 a 1 i j) * spiralRearr g j by
      have htot_eq :
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), f i * M * g j) =
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), spiralRearr f i * M * spiralRearr g j) := by
        have h1 : ∀ (u v : Fin (k + 2) → ℝ),
            (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), u i * M * v j) =
            M * (∑ i, u i) * (∑ j, v j) := by
          intro u v
          calc (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), u i * M * v j)
              = ∑ i : Fin (k + 2), (M * u i) * (∑ j : Fin (k + 2), v j) := by
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
            _ = (∑ i : Fin (k + 2), M * u i) * (∑ j : Fin (k + 2), v j) := by
                rw [← Finset.sum_mul]
            _ = M * (∑ i, u i) * (∑ j, v j) := by rw [← Finset.mul_sum]
        rw [h1, h1, hsum_f, hsum_g]
      have hlhs_split :
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), f i * (M - genToeplitz x0 a π i j) * g j) =
          (∑ i, ∑ j, f i * M * g j) - (∑ i, ∑ j, f i * genToeplitz x0 a π i j * g j) := by
        simp_rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      have hrhs_split :
          (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
            spiralRearr f i * (M - genToeplitz x0 a 1 i j) * spiralRearr g j) =
          (∑ i, ∑ j, spiralRearr f i * M * spiralRearr g j) -
          (∑ i, ∑ j, spiralRearr f i * genToeplitz x0 a 1 i j * spiralRearr g j) := by
        simp_rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hlhs_split, hrhs_split, htot_eq] at hK
      linarith
    let w : ℕ → ℝ := fun r => if r = 0 then x0 else if hr : r - 1 < k + 1 then a ⟨r - 1, hr⟩ else M
    let cw : Fin (k + 1) → ℝ := fun r => w (r.1 + 1) - w r.1
    have hcw_nn : ∀ r : Fin (k + 1), 0 ≤ cw r := by
      intro r
      unfold cw w
      by_cases hr0 : r.1 = 0
      · have h0lt : 0 < k + 1 := Nat.succ_pos k
        simp only [hr0, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, h0lt, ↓reduceDIte]
        have := ha0 ⟨0, h0lt⟩
        linarith
      · have h1 : r.1 + 1 ≠ 0 := by omega
        have h2 : r.1 + 1 - 1 < k + 1 := by omega
        have h3 : r.1 - 1 < k + 1 := by omega
        simp only [hr0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
        have := ha_mono (show (⟨r.1 - 1, h3⟩ : Fin (k + 1)) ≤ ⟨r.1 + 1 - 1, h2⟩ by
          show r.1 - 1 ≤ r.1 + 1 - 1; omega)
        linarith
    have hw_tele : ∀ t : ℕ, t ≤ k + 1 →
        M - w t = ∑ r : Fin (k + 1), if t ≤ r.1 then cw r else 0 := by
      intro t ht
      have hwM : w (k + 1) = M := by
        unfold w
        have h1 : k + 1 ≠ 0 := by omega
        have h2 : k + 1 - 1 < k + 1 := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      rw [← hwM]
      have hind : ∀ d : ℕ, ∀ s : ℕ, s + d = k + 1 →
          w (k + 1) - w s = ∑ r : Fin (k + 1), if s ≤ r.1 then cw r else 0 := by
        intro d
        induction d with
        | zero =>
          intro s hs
          have hsk : s = k + 1 := by omega
          subst hsk
          simp only [sub_self]
          symm
          apply Finset.sum_eq_zero; intro r _
          have := r.2
          have hnot : ¬ k + 1 ≤ r.1 := by omega
          simp [hnot]
        | succ t' iht =>
          intro s hs
          have hs_lt : s < k + 1 := by omega
          let sr : Fin (k + 1) := ⟨s, hs_lt⟩
          have hih := iht (s + 1) (by omega)
          have hsplit : (∑ r : Fin (k + 1), if s ≤ r.1 then cw r else 0) =
              cw sr + ∑ r : Fin (k + 1), if s + 1 ≤ r.1 then cw r else 0 := by
            have hterm : ∀ r : Fin (k + 1),
                (if s ≤ r.1 then cw r else 0) =
                (if r = sr then cw r else 0) + (if s + 1 ≤ r.1 then cw r else 0) := by
              intro r
              by_cases heq : r = sr
              · subst heq; simp [sr]
              · have hne : r.1 ≠ s := fun h => heq (Fin.ext h)
                have hiff : s ≤ r.1 ↔ s + 1 ≤ r.1 := by omega
                simp [heq, hiff]
            simp_rw [hterm, Finset.sum_add_distrib]
            rw [Finset.sum_ite_eq' Finset.univ sr cw]
            simp
          rw [hsplit, ← hih]
          unfold cw; dsimp [sr]; ring
      exact hind (k + 1 - t) t (by omega)
    have hK_pi : ∀ i j : Fin (k + 2),
        M - genToeplitz x0 a π i j =
        ∑ r : Fin (k + 1), cw r *
          (if (if h : i = j then True else (π (distIdx h)).1 < r.1) then (1 : ℝ) else 0) := by
      intro i j
      by_cases h : i = j
      · subst h
        have hgt : genToeplitz x0 a π i i = w 0 := by simp [genToeplitz, w]
        rw [hgt, hw_tele 0 (Nat.zero_le _)]
        apply Finset.sum_congr rfl; intro r _
        simp
      · have hgt : genToeplitz x0 a π i j = w ((π (distIdx h)).1 + 1) := by
          unfold genToeplitz w
          have h1 : (π (distIdx h)).1 + 1 ≠ 0 := by omega
          simp only [h, h1, Nat.add_sub_cancel, (π (distIdx h)).2, ↓reduceDIte, ↓reduceIte]
        rw [hgt, hw_tele ((π (distIdx h)).1 + 1) (by have := (π (distIdx h)).2; omega)]
        apply Finset.sum_congr rfl; intro r _
        have hiff : (π (distIdx h)).1 + 1 ≤ r.1 ↔ (π (distIdx h)).1 < r.1 := by omega
        simp only [h, ↓reduceDIte, hiff]
        split_ifs <;> ring
    have hK_one : ∀ i j : Fin (k + 2),
        M - genToeplitz x0 a 1 i j =
        ∑ r : Fin (k + 1), cw r * (if natDist i.1 j.1 ≤ r.1 then (1 : ℝ) else 0) := by
      intro i j
      have hgt : genToeplitz x0 a 1 i j = w (natDist i.1 j.1) := by
        rw [genToeplitz_one_apply]
        unfold genWeight w
        by_cases h0 : natDist i.1 j.1 = 0
        · simp [h0]
        · have hlt : natDist i.1 j.1 - 1 < k + 1 := by
            have : natDist i.1 j.1 ≤ k + 1 := by unfold natDist; omega
            omega
          simp [h0, hlt]
      rw [hgt, hw_tele (natDist i.1 j.1) (by unfold natDist; omega)]
      apply Finset.sum_congr rfl; intro r _
      split_ifs <;> ring
    have hexp_lhs :
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2), f i * (M - genToeplitz x0 a π i j) * g j) =
        ∑ p : Fin (k + 2), ∑ q : Fin (k + 2), ∑ r : Fin (k + 1),
          (layerWeight f p * layerWeight g q * cw r) *
          (((levelSet f p ×ˢ levelSet g q).filter
            (fun ij => if h : ij.1 = ij.2 then True else (π (distIdx h)).1 < r.1)).card : ℝ) := by
      simp_rw [layer_decomp_f f, layer_decomp_f g, hK_pi]
      exact bilinear_layer_expand (layerWeight f) (layerWeight g) cw (levelSet f) (levelSet g)
        (fun r i j => if h : i = j then True else (π (distIdx h)).1 < r.1)
    have hexp_rhs :
        (∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
          spiralRearr f i * (M - genToeplitz x0 a 1 i j) * spiralRearr g j) =
        ∑ p : Fin (k + 2), ∑ q : Fin (k + 2), ∑ r : Fin (k + 1),
          (layerWeight f p * layerWeight g q * cw r) *
          (((spiralPrefix (k + 1) (p.1 + 1) ×ˢ spiralPrefix (k + 1) (q.1 + 1)).filter
            (fun ij => natDist ij.1.1 ij.2.1 ≤ r.1)).card : ℝ) := by
      simp_rw [layer_decomp_spiralRearr f, layer_decomp_spiralRearr g, hK_one]
      exact bilinear_layer_expand (layerWeight f) (layerWeight g) cw
        (fun p => spiralPrefix (k + 1) (p.1 + 1)) (fun q => spiralPrefix (k + 1) (q.1 + 1))
        (fun r i j => natDist i.1 j.1 ≤ r.1)
    rw [hexp_lhs, hexp_rhs]
    apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro q _
    apply Finset.sum_le_sum; intro r _
    apply mul_le_mul_of_nonneg_left
    · have hind := hlp_indicator (levelSet f p) (levelSet g q) r.1 π
      rw [levelSet_card f p, levelSet_card g q] at hind
      exact_mod_cast hind
    · exact mul_nonneg (mul_nonneg (layerWeight_nonneg hf p) (layerWeight_nonneg hg q)) (hcw_nn r)

/-- **Unconditional Theorem A(1) (Capacity Minimization for General Sorted Toeplitz Matrices)**:
No `HLP371` hypothesis needed! -/
theorem cap_min_general_unconditional {m : ℕ} {x0 : ℝ} {a : Fin m → ℝ}
    (hx0 : 0 < x0) (ha0 : ∀ d, x0 ≤ a d) (ha_mono : Monotone a) (π : Equiv.Perm (Fin m)) :
    cap (genToeplitz x0 a 1) ≤ cap (genToeplitz x0 a π) :=
  cap_min_general (hlp371_proved m) hx0 ha0 ha_mono π

/-- **Unconditional Theorem A(2) (Quantitative Capacity Lower Bound)**:
No `HLP371` hypothesis needed! -/
theorem log_cap_ratio_ge_of_scaling {m : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin m)) {d : Fin (m + 1) → ℝ}
    (hd : IsSinkhornScaling (toeplitzMatrix π) d) :
    (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) ≤
      Real.log (cap (toeplitzMatrix π) / cap (T0 m)) :=
  log_cap_ratio_ge hm (hlp371_proved m) π hd

end ToeplitzPerm
