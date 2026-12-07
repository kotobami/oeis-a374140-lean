import ToeplitzPerm.PolarizationConjecture
import Mathlib.Data.Int.Interval

/-!
# Reduction of OEIS A374140 to two-point rearrangement

The monotonicity of the permanent under polarization remains the explicit hypothesis.
-/

open Finset BigOperators

namespace ToeplitzPerm

private def diagonalWindow (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)) m

private lemma mem_diagonalWindow {m : ℕ} {x : ℤ} :
    x ∈ diagonalWindow m ↔ |x| ≤ (m : ℤ) := by
  rw [diagonalWindow, mem_Icc, abs_le]

private lemma window_values (m : ℕ) (v : ℤ → ℕ) :
    (diagonalWindow m).val.map v =
      (Multiset.range (2 * (m + 1) - 1)).map (fun k : ℕ => v ((k : ℤ) - m)) := by
  let f : ℕ → ℤ := fun k => (k : ℤ) - m
  have hf : Set.InjOn f (↑(range (2 * (m + 1) - 1)) : Set ℕ) := by
    intro a _ b _ hab
    dsimp [f] at hab
    omega
  have himage : (range (2 * (m + 1) - 1)).image f = diagonalWindow m := by
    ext x
    rw [mem_image, mem_diagonalWindow, abs_le]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := mem_range.mp ha
      dsimp [f]
      omega
    · intro hx
      refine ⟨(x + (m : ℤ)).toNat, mem_range.mpr ?_, ?_⟩
      · omega
      · dsimp [f]
        omega
  rw [← himage, image_val_of_injOn hf, Multiset.map_map, range_val]
  rfl

private def windowReflection (m : ℕ) (q x : ℤ) : ℤ :=
  if |q - x| ≤ (m : ℤ) then q - x else x

private lemma reflection_mem {m : ℕ} {q x : ℤ} (hx : x ∈ diagonalWindow m) :
    windowReflection m q x ∈ diagonalWindow m := by
  by_cases hy : |q - x| ≤ (m : ℤ)
  · simpa [windowReflection, hy] using (mem_diagonalWindow.mpr hy)
  · simpa [windowReflection, hy] using hx

private lemma reflection_twice {m : ℕ} {q x : ℤ} (hx : x ∈ diagonalWindow m) :
    windowReflection m q (windowReflection m q x) = x := by
  have h := mem_diagonalWindow.mp hx
  have hxx : q - (q - x) = x := by omega
  by_cases hy : |q - x| ≤ (m : ℤ) <;> simp [windowReflection, hy, hxx, h]

private lemma sum_window_reflection {M : Type*} [AddCommMonoid M] (m : ℕ) (q : ℤ)
    (f : ℤ → M) : (∑ x ∈ diagonalWindow m, f (windowReflection m q x)) =
      ∑ x ∈ diagonalWindow m, f x := by
  exact Finset.sum_bij' (fun x _ => windowReflection m q x)
    (fun x _ => windowReflection m q x)
    (fun _ hx => reflection_mem hx) (fun _ hx => reflection_mem hx)
    (fun _ hx => reflection_twice hx) (fun _ hx => reflection_twice hx)
    (fun _ _ => rfl)

private lemma polarization_pair_sum {M : Type*} [AddCommMonoid M]
    (m : ℕ) (q : ℤ) (v : ℤ → ℕ) (f : ℕ → M) (x : ℤ) (hx : x ∈ diagonalWindow m) :
    f (polarize (m + 1) q v x) + f (polarize (m + 1) q v (windowReflection m q x)) =
      f (v x) + f (v (windowReflection m q x)) := by
  have hx' := mem_diagonalWindow.mp hx
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  have hxx : q - (q - x) = x := by omega
  by_cases hy : |q - x| ≤ (m : ℤ)
  · simp only [windowReflection, hy, ite_true, polarize, hm, hxx, hx', true_and]
    rcases lt_trichotomy |x| |q - x| with h | h | h
    · rcases le_total (v x) (v (q - x)) with hval | hval
      · simp [h, not_lt_of_gt h, min_eq_left hval, max_eq_left hval]
      · simp [h, not_lt_of_gt h, min_eq_right hval, max_eq_right hval, add_comm]
    · simp [h]
    · rcases le_total (v x) (v (q - x)) with hval | hval
      · simp [h, not_lt_of_gt h, min_eq_right hval, max_eq_right hval, add_comm]
      · simp [h, not_lt_of_gt h, min_eq_left hval, max_eq_left hval]
  · simp [windowReflection, hy, polarize]

private lemma polarization_window_values (m : ℕ) (q : ℤ) (v : ℤ → ℕ) :
    (diagonalWindow m).val.map (polarize (m + 1) q v) = (diagonalWindow m).val.map v := by
  apply Multiset.ext.mpr
  intro a
  let f : ℕ → ℕ := fun b => if a = b then 1 else 0
  have hs : (∑ x ∈ diagonalWindow m, f (polarize (m + 1) q v x)) =
      ∑ x ∈ diagonalWindow m, f (v x) := by
    have hp := Finset.sum_congr rfl fun x hx => polarization_pair_sum m q v f x hx
    simp only [Finset.sum_add_distrib] at hp
    rw [sum_window_reflection m q (fun x => f (polarize (m + 1) q v x)),
      sum_window_reflection m q (fun x => f (v x))] at hp
    omega
  simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter, f] using hs

private lemma polarization_arrangement {m : ℕ} {q : ℤ} {v : ℤ → ℕ}
    (hv : IsAPArrangement (m + 1) v) : IsAPArrangement (m + 1) (polarize (m + 1) q v) := by
  unfold IsAPArrangement at hv ⊢
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  simp only [hm] at hv ⊢
  rw [← window_values, polarization_window_values, window_values]
  exact hv

private def defectWeight (m : ℕ) (x : ℤ) : ℕ := m + 1 - x.natAbs

private def windowDefect (m : ℕ) (v : ℤ → ℕ) : ℕ :=
  ∑ x ∈ diagonalWindow m, defectWeight m x * v x

private lemma defectWeight_lt {m : ℕ} {x y : ℤ}
    (hy : |y| ≤ (m : ℤ)) (h : |x| < |y|) :
    defectWeight m y < defectWeight m x := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
  rw [Int.abs_eq_natAbs, Int.ofNat_le] at hy
  unfold defectWeight
  omega

private lemma product_pair_lt {a b u v : ℕ} (hab : b < a) (huv : v < u) :
    a * v + b * u < a * u + b * v := by
  have h : (a - b) * (u - v) + (a * v + b * u) = a * u + b * v := by
    zify [Nat.le_of_lt hab, Nat.le_of_lt huv]
    ring
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt huv)
  omega

private lemma pair_defect (m : ℕ) (q : ℤ) (v : ℤ → ℕ) (x : ℤ)
    (hx : x ∈ diagonalWindow m) :
    let w := polarize (m + 1) q v
    let y := windowReflection m q x
    let f := defectWeight m
    (f x * w x + f y * w y ≤ f x * v x + f y * v y) ∧
      (|x| < |y| → v y < v x → f x * w x + f y * w y < f x * v x + f y * v y) := by
  dsimp only
  have hx' := mem_diagonalWindow.mp hx
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  have hxx : q - (q - x) = x := by omega
  by_cases hy : |q - x| ≤ (m : ℤ)
  · simp only [windowReflection, hy, ite_true, polarize, hm, hxx, hx', true_and]
    rcases lt_trichotomy |x| |q - x| with h | h | h
    · have hw := defectWeight_lt hy h
      by_cases hv : v (q - x) < v x
      · have hp := product_pair_lt hw hv
        simp [h, not_lt_of_gt h, min_eq_right (le_of_lt hv), max_eq_right (le_of_lt hv),
          hp, le_of_lt hp]
      · have hv' := le_of_not_gt hv
        simp [h, not_lt_of_gt h, min_eq_left hv', max_eq_left hv', hv]
    · simp [h]
    · have hw := defectWeight_lt hx' h
      by_cases hv : v x < v (q - x)
      · have hp := product_pair_lt hw hv
        have hp' : defectWeight m x * v (q - x) + defectWeight m (q - x) * v x <
            defectWeight m x * v x + defectWeight m (q - x) * v (q - x) := by
          simpa only [add_comm] using hp
        simp [h, not_lt_of_gt h, min_eq_right (le_of_lt hv), max_eq_right (le_of_lt hv),
          le_of_lt hp']
      · have hv' := le_of_not_gt hv
        simp [h, not_lt_of_gt h, min_eq_left hv', max_eq_left hv']
  · simp [windowReflection, hy, polarize]

private lemma polarization_defect_lt {m : ℕ} {v : ℤ → ℕ} {x y : ℤ}
    (hx : x ∈ diagonalWindow m) (hy : y ∈ diagonalWindow m)
    (hxy : |x| < |y|) (hv : v y < v x) :
    windowDefect m (polarize (m + 1) (x + y) v) < windowDefect m v := by
  let q := x + y
  let w := polarize (m + 1) q v
  let f := defectWeight m
  let R := windowReflection m q
  have hR : windowReflection m q x = y := by
    have hsub : q - x = y := by dsimp [q]; omega
    simp [windowReflection, hsub, mem_diagonalWindow.mp hy]
  have hsum : (∑ i ∈ diagonalWindow m, (f i * w i + f (R i) * w (R i))) <
      ∑ i ∈ diagonalWindow m, (f i * v i + f (R i) * v (R i)) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact (pair_defect m q v i hi).1
    · refine ⟨x, hx, (pair_defect m q v x hx).2 ?_ ?_⟩
      · rw [hR]; exact hxy
      · rw [hR]; exact hv
  simp only [Finset.sum_add_distrib, R] at hsum
  rw [sum_window_reflection m q (fun i => f i * w i),
    sum_window_reflection m q (fun i => f i * v i)] at hsum
  change (∑ i ∈ diagonalWindow m, f i * w i) < ∑ i ∈ diagonalWindow m, f i * v i
  omega

private lemma symmetric_window_values (m : ℕ) (f : ℕ → ℕ) :
    (diagonalWindow m).val.map (fun x => f x.natAbs) =
      {f 0} + (Multiset.range m).map (fun k => f (k + 1)) +
        (Multiset.range m).map (fun k => f (k + 1)) := by
  let p : ℕ → ℤ := fun k => (k : ℤ) + 1
  let b : ℕ → ℤ := fun k => -((k : ℤ) + 1)
  let plus := (range m).image p
  let minus := (range m).image b
  have hplus : Disjoint ({0} : Finset ℤ) plus := by
    rw [disjoint_left]
    intro x hx hm
    rcases mem_image.mp hm with ⟨k, _, hk⟩
    rw [mem_singleton] at hx
    dsimp [p] at hk
    omega
  have hminus : Disjoint (({0} : Finset ℤ).disjUnion plus hplus) minus := by
    rw [disjoint_left]
    intro x hx hm
    rcases mem_image.mp hm with ⟨k, _, hk⟩
    dsimp [b] at hk
    rcases mem_disjUnion.mp hx with hx | hx
    · rw [mem_singleton] at hx
      omega
    · rcases mem_image.mp hx with ⟨j, _, hj⟩
      dsimp [p] at hj
      omega
  have hset : diagonalWindow m = (({0} : Finset ℤ).disjUnion plus hplus).disjUnion minus hminus := by
    ext x
    rw [mem_diagonalWindow, abs_le, mem_disjUnion, mem_disjUnion, mem_singleton]
    change (-(m : ℤ) ≤ x ∧ x ≤ m) ↔ (x = 0 ∨ x ∈ (range m).image p) ∨ x ∈ (range m).image b
    simp only [mem_image, mem_range, p, b]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inr ⟨(-x - 1).toNat, by omega, by omega⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨(x - 1).toNat, by omega, by omega⟩)
    · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
  have hp : Set.InjOn p (↑(range m) : Set ℕ) := by
    intro a _ b _ h
    dsimp [p] at h
    omega
  have hb : Set.InjOn b (↑(range m) : Set ℕ) := by
    intro a _ c _ h
    dsimp [b] at h
    omega
  rw [hset, disjUnion_val, disjUnion_val]
  simp only [Multiset.map_add, singleton_val, Multiset.map_singleton, Int.natAbs_zero]
  unfold plus minus
  rw [image_val_of_injOn hp, image_val_of_injOn hb]
  have hpos (k : ℕ) : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  simp only [Multiset.map_map, range_val, Function.comp_def, b, p, Int.natAbs_neg, hpos]

private def rankWeight (m : ℕ) (π : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ m then (π ⟨k - 1, by omega⟩).val + 1 else 1

private lemma range_rankWeight (m : ℕ) (π : Equiv.Perm (Fin m)) :
    (Multiset.range m).map (fun k => rankWeight m π (k + 1)) =
      (Multiset.range m).map (fun k => k + 1) := by
  let p : ℕ → ℕ := fun k => if h : k < m then (π ⟨k, h⟩).val else k
  have hp : Set.InjOn p (↑(range m) : Set ℕ) := by
    intro a ha b hb h
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    simp only [p, ha', hb', dite_true] at h
    exact congrArg Fin.val (π.injective (Fin.ext h))
  have himage : (range m).image p = range m := by
    ext j
    rw [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' := mem_range.mp hk
      simp [p, hk', mem_range]
    · intro hj
      have hj' := mem_range.mp hj
      let k := π.symm ⟨j, hj'⟩
      refine ⟨k.val, mem_range.mpr k.isLt, ?_⟩
      simp [p, k.isLt, k]
  have hmap : (Multiset.range m).map p = Multiset.range m := by
    simpa only [range_val, image_val_of_injOn hp] using congrArg Finset.val himage
  have h : (Multiset.range m).map (fun k => rankWeight m π (k + 1)) =
      (Multiset.range m).map (fun k => p k + 1) := by
    apply Multiset.map_congr rfl
    intro k hk
    have hk' := Multiset.mem_range.mp hk
    have hb : 1 ≤ k + 1 ∧ k + 1 ≤ m := by omega
    simp [rankWeight, p, hk', hb]
  rw [h]
  change (Multiset.range m).map ((fun k : ℕ => k + 1) ∘ p) = _
  rw [← Multiset.map_map, hmap]

private def permutationDiag (m : ℕ) (π : Equiv.Perm (Fin m)) (x : ℤ) : ℕ :=
  rankWeight m π x.natAbs

private lemma permutationDiag_arrangement (m : ℕ) (π : Equiv.Perm (Fin m)) :
    IsAPArrangement (m + 1) (permutationDiag m π) := by
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  unfold IsAPArrangement
  rw [hm, ← window_values m (permutationDiag m π)]
  change (diagonalWindow m).val.map (fun x => rankWeight m π x.natAbs) = _
  rw [symmetric_window_values, range_rankWeight]
  simp [rankWeight]

private lemma sortedDiag_arrangement (m : ℕ) : IsAPArrangement (m + 1) sortedDiag := by
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  have hs : sortedDiag = fun x => max 1 x.natAbs := by
    funext x
    by_cases hx : x = 0
    · simp [sortedDiag, hx]
    · have hpos : 1 ≤ x.natAbs := by omega
      simp [sortedDiag, hx, max_eq_right hpos]
  unfold IsAPArrangement
  rw [hm, ← window_values, hs, symmetric_window_values]
  simp

private lemma fixed_values {m : ℕ} {v : ℤ → ℕ}
    (hv : IsAPArrangement (m + 1) v)
    (hmono : ∀ x ∈ diagonalWindow m, ∀ y ∈ diagonalWindow m, |x| < |y| → v x ≤ v y) :
    ∀ x ∈ diagonalWindow m, v x = sortedDiag x := by
  have hsorted := sortedDiag_arrangement m
  have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
  unfold IsAPArrangement at hv hsorted
  simp only [hm, ← window_values] at hv hsorted
  have hmset := hv.trans hsorted.symm
  have hcard (p : ℕ → Prop) [DecidablePred p] :
      ((diagonalWindow m).filter (fun x => p (v x))).card =
        ((diagonalWindow m).filter (fun x => p (sortedDiag x))).card := by
    simpa only [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def] using
      congrArg (Multiset.countP p) hmset
  have hs : ∀ x : ℤ, sortedDiag x = max 1 x.natAbs := by
    intro x
    by_cases hx : x = 0
    · simp [sortedDiag, hx]
    · have hpos : 1 ≤ x.natAbs := by omega
      simp [sortedDiag, hx, max_eq_right hpos]
  intro x hx
  rcases lt_trichotomy (v x) (sortedDiag x) with h | h | h
  · let p := fun k : ℕ => k < sortedDiag x
    have hsub : (diagonalWindow m).filter (fun y => p (sortedDiag y)) ⊆
        (diagonalWindow m).filter (fun y => p (v y)) := by
      intro y hy
      obtain ⟨hy, hpy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy, ?_⟩
      have habs : |y| < |x| := by
        dsimp [p] at hpy
        rw [hs y, hs x] at hpy
        simp only [Int.abs_eq_natAbs, Int.ofNat_lt]
        omega
      exact (hmono y hy x hx habs).trans_lt h
    have he := eq_of_subset_of_card_le hsub (hcard p).le
    have hm : x ∈ (diagonalWindow m).filter (fun y => p (v y)) := mem_filter.mpr ⟨hx, h⟩
    rw [← he] at hm
    exact False.elim ((Nat.lt_irrefl _) (mem_filter.mp hm).2)
  · exact h
  · let p := fun k : ℕ => k ≤ sortedDiag x
    have hsub : (diagonalWindow m).filter (fun y => p (v y)) ⊆
        (diagonalWindow m).filter (fun y => p (sortedDiag y)) := by
      intro y hy
      obtain ⟨hy, hpy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy, ?_⟩
      by_cases habs : |x| < |y|
      · exact False.elim ((not_le_of_gt (h.trans_le (hmono x hx y hy habs))) hpy)
      · dsimp [p]
        rw [hs y, hs x]
        simp only [Int.abs_eq_natAbs, Int.ofNat_lt] at habs
        omega
    have he := eq_of_subset_of_card_le hsub (hcard p).ge
    have hm : x ∈ (diagonalWindow m).filter (fun y => p (sortedDiag y)) :=
      mem_filter.mpr ⟨hx, le_rfl⟩
    rw [← he] at hm
    exact False.elim ((not_le_of_gt h) (mem_filter.mp hm).2)

private lemma offset_mem (m : ℕ) (i j : Fin (m + 1)) :
    (j : ℤ) - (i : ℤ) ∈ diagonalWindow m := by
  rw [mem_diagonalWindow, abs_le]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma toepOfDiag_permutationDiag (m : ℕ) (π : Equiv.Perm (Fin m)) :
    toepOfDiag (m + 1) (permutationDiag m π) = toeplitzMatrixNat (n := m + 1) π := by
  ext i j
  unfold toepOfDiag permutationDiag rankWeight toeplitzMatrixNat
  by_cases hij : i = j
  · subst j
    simp
  · have habs : ((j : ℤ) - (i : ℤ)).natAbs = natDist i.val j.val := by
      unfold natDist
      omega
    have hvneq := Fin.val_ne_of_ne hij
    have hmem := mem_diagonalWindow.mp (offset_mem m i j)
    have hrank : 1 ≤ ((j : ℤ) - (i : ℤ)).natAbs ∧ ((j : ℤ) - (i : ℤ)).natAbs ≤ m := by
      rw [Int.abs_eq_natAbs, Int.ofNat_le] at hmem
      exact ⟨by omega, hmem⟩
    rw [dite_eq_left hrank, dite_eq_right hij]
    congr 2
    apply congrArg π
    exact Fin.ext (congrArg (fun k : ℕ => k - 1) habs)

private lemma sorted_permanent_le_of_polarization (m : ℕ)
    (hp : PolarizationConjecture (m + 1)) (v : ℤ → ℕ) (hv : IsAPArrangement (m + 1) v) :
    (T0Nat (m + 1)).permanent ≤ (toepOfDiag (m + 1) v).permanent := by
  classical
  let P : ℕ → Prop := fun d => ∃ u : ℤ → ℕ, IsAPArrangement (m + 1) u ∧
    (toepOfDiag (m + 1) u).permanent ≤ (toepOfDiag (m + 1) v).permanent ∧
    windowDefect m u = d
  have hex : ∃ d, P d := ⟨windowDefect m v, v, hv, le_rfl, rfl⟩
  obtain ⟨u, hu, hperm, hdef⟩ := Nat.find_spec hex
  have hmono : ∀ x ∈ diagonalWindow m, ∀ y ∈ diagonalWindow m, |x| < |y| → u x ≤ u y := by
    intro x hx y hy hxy
    by_contra! hbad
    have hq : x + y ≠ 0 := by
      intro he
      have he' : y = -x := by omega
      rw [he', abs_neg] at hxy
      exact lt_irrefl _ hxy
    let w := polarize (m + 1) (x + y) u
    have hP : P (windowDefect m w) := ⟨w, polarization_arrangement hu,
      (hp u (x + y) hq hu).trans hperm, rfl⟩
    have hmin := Nat.find_min' hex hP
    have hlt : windowDefect m w < windowDefect m u := polarization_defect_lt hx hy hxy hbad
    omega
  have hsorted : toepOfDiag (m + 1) u = T0Nat (m + 1) := by
    rw [← toepOfDiag_sortedDiag]
    ext i j
    exact fixed_values hu hmono _ (offset_mem m i j)
  rwa [hsorted] at hperm

/-- Polarization monotonicity at one positive size implies A374140 at that size. -/
theorem oeis_a374140_at_of_polarization (n : ℕ) (hn : 1 ≤ n) (hp : PolarizationConjecture n) :
    OEIS_A374140_At n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro π
  have hle := sorted_permanent_le_of_polarization m hp _ (permutationDiag_arrangement m π)
  rwa [toepOfDiag_permutationDiag] at hle

/-- If polarization never increases the permanent at any size, then A374140 holds at every size. -/
theorem oeis_a374140_conjecture_of_polarization (hp : ∀ n : ℕ, PolarizationConjecture n) :
    OEIS_A374140_Conjecture_Nat :=
  fun n hn => oeis_a374140_at_of_polarization n hn (hp n)

end ToeplitzPerm
