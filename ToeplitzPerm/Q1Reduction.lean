import ToeplitzPerm.PolarizationConjecture
import Mathlib.Data.Int.Interval

/-!
# Reduction of OEIS A374140 to the (q=1) step

The symmetric input puts (1) at the center and one permutation of (1,…,m) on each
of the two zigzag arms. The (q=1) and (q=-1) steps exchange neighboring inverted
values within each arm. The second inequality follows from the first by transposition.

Among arm arrangements whose permanents are at most that of the input, choose one
minimizing a natural-number defect. An inverted neighboring pair would yield a smaller
defect at a permanent at most the earlier value. Therefore each arm is sorted.

The permanent comparison is an explicit hypothesis.
-/

open Finset BigOperators

namespace ToeplitzPerm

private def diagonalWindow (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)) m

private lemma mem_diagonalWindow {m : ℕ} {x : ℤ} :
    x ∈ diagonalWindow m ↔ |x| ≤ (m : ℤ) := by
  rw [diagonalWindow, mem_Icc, abs_le]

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

/-! ## The two adjacent-reflection arms -/

/-- The two arms have offsets (1,-2,3,-4,ldots) and their negatives. -/
def zigzagOffset (side : Bool) (k : ℕ) : ℤ :=
  if (k % 2 = 1) = (side = true) then k else -(k : ℤ)

private lemma zigzag_abs (side : Bool) (k : ℕ) : (zigzagOffset side k).natAbs = k := by
  unfold zigzagOffset
  split <;> simp

private lemma zigzag_neg (side : Bool) (k : ℕ) :
    zigzagOffset (!side) k = -zigzagOffset side k := by
  cases side <;> by_cases h : k % 2 = 1 <;> simp [zigzagOffset, h]

private lemma zigzag_sum_succ (side : Bool) (k : ℕ) :
    zigzagOffset side k + zigzagOffset side (k + 1) = 1 ∨
      zigzagOffset side k + zigzagOffset side (k + 1) = -1 := by
  have hp : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
  cases side <;> by_cases h : k % 2 = 1 <;> simp [zigzagOffset, h, hp]

/-- The signed offsets at depths (1,…,m) on the indicated zigzag arm. -/
def zigzagArmWindow (m : ℕ) (side : Bool) : Finset ℤ :=
  (range m).image fun k => zigzagOffset side (k + 1)

private lemma mem_zigzagArmWindow {m : ℕ} {side : Bool} {x : ℤ} :
    x ∈ zigzagArmWindow m side ↔ 0 < x.natAbs ∧ x.natAbs ≤ m ∧
      x = zigzagOffset side x.natAbs := by
  unfold zigzagArmWindow
  rw [mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [zigzag_abs]
    have hk' := mem_range.mp hk
    exact ⟨by omega, by omega, True.intro⟩
  · rintro ⟨hpos, hle, heq⟩
    refine ⟨x.natAbs - 1, mem_range.mpr (by omega), ?_⟩
    rw [show x.natAbs - 1 + 1 = x.natAbs by omega]
    exact heq.symm

private lemma arm_vals (m : ℕ) (side : Bool) (v : ℤ → ℕ) :
    (zigzagArmWindow m side).val.map v =
      (Multiset.range m).map (fun k => v (zigzagOffset side (k + 1))) := by
  have hinj : Set.InjOn (fun k : ℕ => zigzagOffset side (k + 1)) ↑(range m) := by
    intro a _ b _ h
    have hh := congrArg Int.natAbs h
    simp only [zigzag_abs] at hh
    omega
  rw [zigzagArmWindow, image_val_of_injOn hinj, Multiset.map_map, range_val]
  rfl

private lemma mirror_arm {m : ℕ} {side : Bool} {q x : ℤ}
    (hq : q = 1 ∨ q = -1) (hx : x ∈ zigzagArmWindow m side) (hy₀ : q-x ≠ 0)
    (hy : |q-x| ≤ (m : ℤ)) : q-x ∈ zigzagArmWindow m side := by
  have habs : (q-x).natAbs ≤ m := by exact_mod_cast (Int.abs_eq_natAbs (q-x)).symm ▸ hy
  rw [mem_zigzagArmWindow] at hx ⊢
  refine ⟨by omega, habs, ?_⟩
  have hpos := hx.1
  have hzig := hx.2.2
  have xs : ((x.natAbs : ℤ) = x ∨ -(x.natAbs : ℤ) = x) := by omega
  rcases hq with rfl | rfl <;> rcases xs with hs | hs
  · have he : (1-x).natAbs + 1 = x.natAbs := by omega
    have hp : (1-x).natAbs % 2 = 1 ↔ x.natAbs % 2 ≠ 1 := by omega
    simp only [zigzagOffset] at hzig ⊢
    cases side <;> by_cases hh : x.natAbs % 2 = 1 <;>
      simp [hh, hp] at hzig ⊢ <;> rw [Int.abs_eq_natAbs] at * <;> omega
  · have he : (1-x).natAbs = x.natAbs + 1 := by omega
    have hp : (1-x).natAbs % 2 = 1 ↔ x.natAbs % 2 ≠ 1 := by omega
    simp only [zigzagOffset] at hzig ⊢
    cases side <;> by_cases hh : x.natAbs % 2 = 1 <;>
      simp [hh, hp] at hzig ⊢ <;> rw [Int.abs_eq_natAbs] at * <;> omega
  · have he : (-1-x).natAbs = x.natAbs + 1 := by omega
    have hp : (-1-x).natAbs % 2 = 1 ↔ x.natAbs % 2 ≠ 1 := by omega
    simp only [zigzagOffset] at hzig ⊢
    cases side <;> by_cases hh : x.natAbs % 2 = 1 <;>
      simp [hh, hp] at hzig ⊢ <;> rw [Int.abs_eq_natAbs] at * <;> omega
  · have he : (-1-x).natAbs + 1 = x.natAbs := by omega
    have hp : (-1-x).natAbs % 2 = 1 ↔ x.natAbs % 2 ≠ 1 := by omega
    simp only [zigzagOffset] at hzig ⊢
    cases side <;> by_cases hh : x.natAbs % 2 = 1 <;>
      simp [hh, hp] at hzig ⊢ <;> rw [Int.abs_eq_natAbs] at * <;> omega

/-- The center is 1 and each zigzag arm carries the values 1 through (m) once. -/
def IsZigzagArrangement (m : ℕ) (v : ℤ → ℕ) : Prop :=
  v 0 = 1 ∧ ∀ side : Bool,
    (zigzagArmWindow m side).val.map v = (Multiset.range m).map (fun k => k+1)

/-- It suffices to compare the reflection (x mapsto 1 - x) on zigzag arrangements. -/
def Q1PolarizationConjecture (m : ℕ) : Prop :=
  ∀ v : ℤ → ℕ, IsZigzagArrangement m v →
    (toepOfDiag (m+1) (polarize (m+1) 1 v)).permanent ≤
      (toepOfDiag (m+1) v).permanent


private lemma value_pos_of_arm {m : ℕ} {v : ℤ → ℕ} (hv : IsZigzagArrangement m v)
    {side : Bool} {x : ℤ} (hx : x ∈ zigzagArmWindow m side) : 1 ≤ v x := by
  have hmem : v x ∈ (zigzagArmWindow m side).val.map v := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hv.2 side] at hmem
  rcases Multiset.mem_map.mp hmem with ⟨_, _, he⟩
  omega

private lemma zigzagArmWindow_subset {m : ℕ} {side : Bool} {x : ℤ} (hx : x ∈ zigzagArmWindow m side) :
    x ∈ diagonalWindow m := by
  have hh := (mem_zigzagArmWindow.mp hx).2.1
  rw [mem_diagonalWindow, Int.abs_eq_natAbs, Int.ofNat_le]
  exact hh

private lemma arm_or_zero_of_window {m : ℕ} {x : ℤ} (hx : x ∈ diagonalWindow m) :
    x = 0 ∨ ∃ side : Bool, x ∈ zigzagArmWindow m side := by
  by_cases h : x = 0
  · exact Or.inl h
  · right
    have hs : ((x.natAbs : ℤ) = x ∨ -(x.natAbs : ℤ) = x) := by omega
    have hh : x.natAbs ≤ m := by
      have hh' := mem_diagonalWindow.mp hx
      rwa [Int.abs_eq_natAbs, Int.ofNat_le] at hh'
    rcases hs with hs | hs <;> by_cases hp : x.natAbs % 2 = 1
    · exact ⟨true, mem_zigzagArmWindow.mpr ⟨by omega, hh, by simp [zigzagOffset, hp, hs]⟩⟩
    · exact ⟨false, mem_zigzagArmWindow.mpr ⟨by omega, hh, by simp [zigzagOffset, hp, hs]⟩⟩
    · exact ⟨false, mem_zigzagArmWindow.mpr ⟨by omega, hh, by simpa [zigzagOffset, hp] using hs.symm⟩⟩
    · exact ⟨true, mem_zigzagArmWindow.mpr ⟨by omega, hh, by simpa [zigzagOffset, hp] using hs.symm⟩⟩

private def armReflection (m : ℕ) (side : Bool) (q x : ℤ) : ℤ :=
  if q-x ∈ zigzagArmWindow m side then q-x else x

private lemma armReflection_mem {m : ℕ} {side : Bool} {q x : ℤ}
    (hx : x ∈ zigzagArmWindow m side) : armReflection m side q x ∈ zigzagArmWindow m side := by
  unfold armReflection
  split <;> assumption

private lemma armReflection_twice {m : ℕ} {side : Bool} {q x : ℤ}
    (hx : x ∈ zigzagArmWindow m side) :
    armReflection m side q (armReflection m side q x) = x := by
  have he : q-(q-x) = x := by omega
  by_cases hy : q-x ∈ zigzagArmWindow m side <;> simp [armReflection, hy, he, hx]

private lemma sum_arm_reflection {M : Type*} [AddCommMonoid M] (m : ℕ) (side : Bool) (q : ℤ)
    (f : ℤ → M) : (∑ x ∈ zigzagArmWindow m side, f (armReflection m side q x)) =
      ∑ x ∈ zigzagArmWindow m side, f x := by
  exact Finset.sum_bij' (fun x _ => armReflection m side q x)
    (fun x _ => armReflection m side q x)
    (fun _ hx => armReflection_mem hx) (fun _ hx => armReflection_mem hx)
    (fun _ hx => armReflection_twice hx) (fun _ hx => armReflection_twice hx) (fun _ _ => rfl)

private lemma fixed_unpaired_arm {m : ℕ} {v : ℤ → ℕ} {side : Bool} {q x : ℤ}
    (hv : IsZigzagArrangement m v) (hq : q = 1 ∨ q = -1) (hx : x ∈ zigzagArmWindow m side)
    (hy : q-x ∉ zigzagArmWindow m side) : polarize (m+1) q v x = v x := by
  by_cases hyw : |q-x| ≤ (m : ℤ)
  · have he : q-x = 0 := by
      by_contra hh
      exact hy (mirror_arm hq hx hh hyw)
    have hxa : 0 < |x| := by
      have hh := (mem_zigzagArmWindow.mp hx).1
      rw [Int.abs_eq_natAbs, ← Int.natCast_zero, Int.ofNat_lt]
      exact hh
    simp [polarize, he, hv.1, max_eq_left (value_pos_of_arm hv hx), hxa,
      mem_diagonalWindow.mp (zigzagArmWindow_subset hx), not_lt_of_ge (le_of_lt hxa)]
  · simp [polarize, hyw]

private lemma polarization_arm_pair_sum {M : Type*} [AddCommMonoid M]
    {m : ℕ} {q : ℤ} {v : ℤ → ℕ} (hv : IsZigzagArrangement m v)
    (hq : q = 1 ∨ q = -1) (side : Bool) (f : ℕ → M) (x : ℤ) (hx : x ∈ zigzagArmWindow m side) :
    f (polarize (m + 1) q v x) + f (polarize (m + 1) q v (armReflection m side q x)) =
      f (v x) + f (v (armReflection m side q x)) := by
  by_cases hy : q-x ∈ zigzagArmWindow m side
  · have hyw := mem_diagonalWindow.mp (zigzagArmWindow_subset hy)
    simpa [armReflection, hy, windowReflection, hyw] using
      (polarization_pair_sum m q v f x (zigzagArmWindow_subset hx))
  · simp [armReflection, hy, fixed_unpaired_arm hv hq hx hy]

private lemma polarization_zigzag {m : ℕ} {q : ℤ} {v : ℤ → ℕ}
    (hv : IsZigzagArrangement m v) (hq : q = 1 ∨ q = -1) :
    IsZigzagArrangement m (polarize (m+1) q v) := by
  refine ⟨?_, ?_⟩
  · have hm : (↑(m + 1) : ℤ) - 1 = m := by omega
    have hqpos : 0 < |q| := by rcases hq with rfl | rfl <;> simp
    by_cases hqw : |q| ≤ (m : ℤ)
    · have hw := mem_diagonalWindow.mpr hqw
      have hq0 : q ≠ 0 := by omega
      obtain ⟨side, hs⟩ := (arm_or_zero_of_window hw).resolve_left hq0
      simp [polarize, hqw, hv.1, hqpos, min_eq_left (value_pos_of_arm hv hs)]
    · simp [polarize, hqw, hv.1]
  · intro side
    rw [← hv.2 side]
    apply Multiset.ext.mpr
    intro a
    let f : ℕ → ℕ := fun b => if a = b then 1 else 0
    have hs : (∑ x ∈ zigzagArmWindow m side, f (polarize (m+1) q v x)) =
        ∑ x ∈ zigzagArmWindow m side, f (v x) := by
      have hp := Finset.sum_congr rfl fun x hx => polarization_arm_pair_sum hv hq side f x hx
      simp only [Finset.sum_add_distrib] at hp
      rw [sum_arm_reflection m side q (fun x => f (polarize (m+1) q v x)),
        sum_arm_reflection m side q (fun x => f (v x))] at hp
      omega
    simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter, f]
      using hs

private lemma reflect_neg_keeps_zigzag {m : ℕ} {v : ℤ → ℕ} (hv : IsZigzagArrangement m v) :
    IsZigzagArrangement m (fun x => v (-x)) := by
  refine ⟨by simpa using hv.1, fun side => ?_⟩
  rw [arm_vals]
  have hh := hv.2 (!side)
  rw [arm_vals] at hh
  simpa only [zigzag_neg] using hh

private lemma polarize_neg_arg (n : ℕ) (q x : ℤ) (v : ℤ → ℕ) :
    polarize n (-q) v x = polarize n q (fun y => v (-y)) (-x) := by
  have he : -q-x = -(q-(-x)) := by omega
  unfold polarize
  rw [he, abs_neg, abs_neg]
  simp

private lemma permanent_reflect_neg (n : ℕ) (v : ℤ → ℕ) :
    (toepOfDiag n (fun x => v (-x))).permanent = (toepOfDiag n v).permanent := by
  have he : toepOfDiag n (fun x => v (-x)) = (toepOfDiag n v).transpose := by
    ext i j
    simp only [toepOfDiag, Matrix.transpose_apply]
    congr 1
    omega
  rw [he, Matrix.permanent_transpose]

private lemma q1_implies_each_step {m : ℕ} {v : ℤ → ℕ} {q : ℤ}
    (hp : Q1PolarizationConjecture m) (hv : IsZigzagArrangement m v)
    (hq : q = 1 ∨ q = -1) :
    (toepOfDiag (m+1) (polarize (m+1) q v)).permanent ≤
      (toepOfDiag (m+1) v).permanent := by
  rcases hq with rfl | rfl
  · exact hp v hv
  · have he : polarize (m+1) (-1) v = fun x => polarize (m+1) 1 (fun y => v (-y)) (-x) :=
      funext fun x => polarize_neg_arg (m+1) 1 x v
    rw [he, permanent_reflect_neg, ← permanent_reflect_neg (m+1) v]
    exact hp _ (reflect_neg_keeps_zigzag hv)


private lemma monotone_on_range_of_adjacent {m : ℕ} {f : ℕ → ℕ}
    (h : ∀ k, k+1 < m → f k ≤ f (k+1)) :
    ∀ (k l : ℕ), k ≤ l → l < m → f k ≤ f l := by
  intro k l
  induction l with
  | zero =>
    intro hh _
    have he : k = 0 := by omega
    exact he ▸ le_rfl
  | succ l ih =>
    intro hk hl
    by_cases he : k = l+1
    · simp [he]
    · exact (ih (by omega) (by omega)).trans (h l hl)

private lemma sorted_arm {m : ℕ} {f : ℕ → ℕ}
    (hvals : (Multiset.range m).map f = (Multiset.range m).map (fun k => k+1))
    (hmono : ∀ (k l : ℕ), k ≤ l → l < m → f k ≤ f l) :
    ∀ k, k < m → f k = k+1 := by
  have hcard (p : ℕ → Prop) [DecidablePred p] :
      ((range m).filter (fun k => p (f k))).card =
        ((range m).filter (fun k => p (k+1))).card := by
    have hp := congrArg (Multiset.countP p) hvals
    rw [← range_val] at hp
    simpa only [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def] using hp
  intro k hk
  rcases lt_trichotomy (f k) (k+1) with h | h | h
  · let p := fun t : ℕ => t < k+1
    have hsub : (range m).filter (fun j => p (j+1)) ⊆
        (range m).filter (fun j => p (f j)) := by
      intro j hj
      obtain ⟨hjr, hpj⟩ := mem_filter.mp hj
      have hjk : j ≤ k := by dsimp [p] at hpj; omega
      exact mem_filter.mpr ⟨hjr, (hmono j k hjk hk).trans_lt h⟩
    have he := eq_of_subset_of_card_le hsub (hcard p).le
    have hm : k ∈ (range m).filter (fun j => p (f j)) := mem_filter.mpr ⟨mem_range.mpr hk, h⟩
    rw [← he] at hm
    exact False.elim ((Nat.lt_irrefl _) (mem_filter.mp hm).2)
  · exact h
  · let p := fun t : ℕ => t ≤ k+1
    have hsub : (range m).filter (fun j => p (f j)) ⊆
        (range m).filter (fun j => p (j+1)) := by
      intro j hj
      obtain ⟨hjr, hpj⟩ := mem_filter.mp hj
      have hjk : j < k := by
        by_contra! hh
        exact (not_le_of_gt (h.trans_le (hmono k j hh (mem_range.mp hjr)))) hpj
      exact mem_filter.mpr ⟨hjr, by dsimp [p]; omega⟩
    have he := eq_of_subset_of_card_le hsub (hcard p).ge
    have hm : k ∈ (range m).filter (fun j => p (j+1)) :=
      mem_filter.mpr ⟨mem_range.mpr hk, le_rfl⟩
    rw [← he] at hm
    exact False.elim ((not_le_of_gt h) (mem_filter.mp hm).2)

private lemma permanent_le_of_q1 (m : ℕ) (hp : Q1PolarizationConjecture m) (v : ℤ → ℕ)
    (hv : IsZigzagArrangement m v) :
    (T0Nat (m+1)).permanent ≤ (toepOfDiag (m+1) v).permanent := by
  classical
  let P : ℕ → Prop := fun d => ∃ u : ℤ → ℕ, IsZigzagArrangement m u ∧
    (toepOfDiag (m+1) u).permanent ≤ (toepOfDiag (m+1) v).permanent ∧
    windowDefect m u = d
  have hex : ∃ d, P d := ⟨windowDefect m v, v, hv, le_rfl, rfl⟩
  obtain ⟨u, hu, hperm, hdef⟩ := Nat.find_spec hex
  have hmono (side : Bool) (k : ℕ) (hk : k+1 < m) :
      u (zigzagOffset side (k+1)) ≤ u (zigzagOffset side (k+1+1)) := by
    by_contra! hbad
    let x := zigzagOffset side (k+1)
    let y := zigzagOffset side (k+1+1)
    have hx : x ∈ zigzagArmWindow m side := mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
    have hy : y ∈ zigzagArmWindow m side := mem_image.mpr ⟨k+1, mem_range.mpr hk, rfl⟩
    have hxy : |x| < |y| := by
      simp only [x, y, Int.abs_eq_natAbs, zigzag_abs, Int.ofNat_lt]
      omega
    have hq : x+y = 1 ∨ x+y = -1 := zigzag_sum_succ side (k+1)
    let w := polarize (m+1) (x+y) u
    have hP : P (windowDefect m w) := ⟨w, polarization_zigzag hu hq,
      (q1_implies_each_step hp hu hq).trans hperm, rfl⟩
    have hmin := Nat.find_min' hex hP
    have hlt : windowDefect m w < windowDefect m u :=
      polarization_defect_lt (zigzagArmWindow_subset hx) (zigzagArmWindow_subset hy) hxy hbad
    omega
  have hu_sorted (x : ℤ) (hx : x ∈ diagonalWindow m) : u x = sortedDiag x := by
    rcases arm_or_zero_of_window hx with rfl | ⟨side, hs⟩
    · simpa [sortedDiag] using hu.1
    · have hvls := hu.2 side
      rw [arm_vals] at hvls
      have hh := mem_zigzagArmWindow.mp hs
      have hval := sorted_arm hvls (monotone_on_range_of_adjacent (hmono side))
        (x.natAbs-1) (by omega)
      have he : x.natAbs - 1 + 1 = x.natAbs := by omega
      rw [he, ← hh.2.2] at hval
      have hx0 : x ≠ 0 := by omega
      simpa [sortedDiag, hx0] using hval
  have hsorted : toepOfDiag (m+1) u = T0Nat (m+1) := by
    rw [← toepOfDiag_sortedDiag]
    ext i j
    exact hu_sorted _ (offset_mem m i j)
  rwa [hsorted] at hperm

private lemma permutationDiag_zigzag (m : ℕ) (π : Equiv.Perm (Fin m)) :
    IsZigzagArrangement m (permutationDiag m π) := by
  refine ⟨by simp [permutationDiag, rankWeight], fun side => ?_⟩
  rw [arm_vals]
  simpa only [permutationDiag, zigzag_abs] using range_rankWeight m π

/-- The restricted (q=1) comparison implies A374140 at size (m+1). -/
theorem oeis_a374140_at_of_q1 (m : ℕ) (hp : Q1PolarizationConjecture m) :
    OEIS_A374140_At (m+1) := by
  intro π
  have hle := permanent_le_of_q1 m hp _ (permutationDiag_zigzag m π)
  rwa [toepOfDiag_permutationDiag] at hle

/-- The (q=1) comparison on zigzag arrangements in every size implies A374140. -/
theorem oeis_a374140_conjecture_of_q1 (hp : ∀ m : ℕ, Q1PolarizationConjecture m) :
    OEIS_A374140_Conjecture_Nat := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact oeis_a374140_at_of_q1 m (hp m)

end ToeplitzPerm

#print axioms ToeplitzPerm.oeis_a374140_at_of_q1
#print axioms ToeplitzPerm.oeis_a374140_conjecture_of_q1
