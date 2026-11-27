import ToeplitzPerm.Conjecture
import ToeplitzPerm.SinkhornExistence
import ToeplitzPerm.VanDerWaerden

/-!
# In-Kernel Machine Verification of OEIS A374140 for Small Sizes (`n = 5, 6, 7, 8`)

We verify `OEIS_A374140_At n` completely inside the Lean 4 kernel (ZERO `sorry`, ZERO custom
axioms, ZERO `native_decide`, depending ONLY on `[propext, Classical.choice, Quot.sound]`)
by combining:
1. **Verified Binary-Tree Ryser Permanent (`ryserToeplitzNat`)**: pure `ℕ` inclusion–exclusion
   evaluating `((toeplitzMatrixNat π).permanent : ℤ)` in `O(n · 2^n)` kernel operations.
2. **Certified Rational Sinkhorn Capacity Lower Bound (`cap_T0_ge_of_approx`)**: a 15-line
   proof from `Real.add_one_le_exp` certifying `cap (T0 m)` from a single rational vector `dq`.
3. **Unconditional Δ-Ball Elimination (`perm_gt_T0_of_ball`)**: combining
   `log_cap_ratio_ge_unconditional` (Theorem A(2)), `gurvits_perm_ge_cap` (Gurvits 2008), and
   `cap_T0_ge_of_approx` to eliminate ALL permutations outside `2 * Δ(π) ≤ B` analytically.
4. **Verified Pruned Δ-Ball Enumeration (`permsInBall`)**: generating every permutation with
   `2 * Δ(π) ≤ B` and verifying `(T0Nat m).permanent ≤ (toeplitzMatrixNat π).permanent`
   inside the Lean 4 kernel via `decide`.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-! ### 1. Verified Inclusion–Exclusion Ryser Permanent -/

/-- Inclusion–exclusion Ryser permanent on `Matrix (Fin n) (Fin n) ℤ`. -/
def ryserPermMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ S : Finset (Fin n),
    (if (n - S.card) % 2 = 0 then (1 : ℤ) else -1) * ∏ i : Fin n, ∑ j ∈ S, A i j

private lemma alternating_powerset_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ T ∈ U.powerset, (if (U.card - T.card) % 2 = 0 then (1 : ℤ) else -1)) =
      if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
        have h1 : (∑ T ∈ s.powerset,
              if ((insert a s).card - T.card) % 2 = 0 then (1 : ℤ) else -1) =
            -(∑ T ∈ s.powerset,
              if (s.card - T.card) % 2 = 0 then (1 : ℤ) else -1) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro T hT
          have hle : T.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          rw [hcard_ins]
          have hsub : s.card + 1 - T.card = (s.card - T.card) + 1 := by omega
          rw [hsub]
          by_cases he : (s.card - T.card) % 2 = 0
          · simp [he, Nat.add_mod]
          · have h1 : (s.card - T.card) % 2 = 1 := by omega
            simp [h1, Nat.add_mod]
        have h2 : (∑ T ∈ s.powerset,
              if ((insert a s).card - (insert a T).card) % 2 = 0 then (1 : ℤ) else -1) =
            ∑ T ∈ s.powerset,
              if (s.card - T.card) % 2 = 0 then (1 : ℤ) else -1 := by
          apply Finset.sum_congr rfl; intro T hT
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [hcard_ins, Finset.card_insert_of_notMem haT, Nat.add_sub_add_right]
        rw [h1, h2]; ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        ext x
        have hx := Finset.ext_iff.mp heq x
        by_cases hxa : x = a
        · subst hxa; simp [ha₁, ha₂]
        · simpa [Finset.mem_insert, hxa] using hx
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))

/-- Exact Ryser formula: `ryserPermMat A = A.permanent`. -/
theorem ryserPermMat_eq_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ryserPermMat A = A.permanent := by
  unfold ryserPermMat Matrix.permanent
  -- Expand ∏ i, ∑ j ∈ S, A i j = ∑ f : Fin n → Fin n, if (∀ i, f i ∈ S) then ∏ i, A i (f i) else 0
  have hexp : ∀ S : Finset (Fin n),
      (∏ i : Fin n, ∑ j ∈ S, A i j) =
      ∑ f : Fin n → Fin n, if (∀ i, f i ∈ S) then ∏ i : Fin n, A i (f i) else 0 := by
    intro S
    have h1 : ∀ i : Fin n, (∑ j ∈ S, A i j) = ∑ j : Fin n, if j ∈ S then A i j else 0 := by
      intro i; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1, Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro f _
    by_cases hf : ∀ i, f i ∈ S
    · rw [if_pos hf]; apply Finset.prod_congr rfl; intro i _; rw [if_pos (hf i)]
    · rw [if_neg hf]
      push Not at hf
      rcases hf with ⟨i0, hi0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin n → Fin n,
      (∑ S : Finset (Fin n),
        (if (n - S.card) % 2 = 0 then (1 : ℤ) else -1) *
        (if (∀ i, f i ∈ S) then ∏ i : Fin n, A i (f i) else 0)) =
      if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0 := by
    intro f
    let img : Finset (Fin n) := Finset.univ.image f
    let U : Finset (Fin n) := Finset.univ \ img
    have hfilt : ∀ S : Finset (Fin n),
        (if (n - S.card) % 2 = 0 then (1 : ℤ) else -1) *
          (if (∀ i, f i ∈ S) then ∏ i : Fin n, A i (f i) else 0) =
        if img ⊆ S then (if (n - S.card) % 2 = 0 then (1 : ℤ) else -1) * ∏ i : Fin n, A i (f i) else 0 := by
      intro S
      have hiff : (∀ i, f i ∈ S) ↔ img ⊆ S := by
        simp [img, Finset.subset_iff]
      by_cases h : img ⊆ S
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]
    simp_rw [hfilt, ← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => img ⊆ S),
          (if (n - S.card) % 2 = 0 then (1 : ℤ) else -1)) =
        ∑ T ∈ U.powerset, (if (U.card - T.card) % 2 = 0 then (1 : ℤ) else -1) := by
      refine Finset.sum_bij (fun S _ => S \ img) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]; intro x hx
        simp only [Finset.mem_sdiff, U, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : img ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : img ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        refine ⟨T ∪ img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
        have hdisj : Disjoint T img := by
          rw [Finset.disjoint_left]; intro x hxT
          have hxU := Finset.mem_powerset.mp hT hxT
          exact (Finset.mem_sdiff.mp hxU).2
        rw [Finset.union_sdiff_cancel_right hdisj]
      · intro S hS
        have hsub : img ⊆ S := (Finset.mem_filter.mp hS).2
        have hUcard : U.card = n - img.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hScard : (S \ img).card = S.card - img.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have hle1 : img.card ≤ S.card := Finset.card_le_card hsub
        have hle2 : S.card ≤ n := by simpa using Finset.card_le_univ S
        have hdiff : n - S.card = U.card - (S \ img).card := by omega
        rw [hdiff]
    rw [hbij, alternating_powerset_sum]
    have hiff_bij : U = ∅ ↔ Function.Bijective f := by
      have hsurj : U = ∅ ↔ Function.Surjective f := by
        simp only [U, img, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff,
          Finset.mem_univ, Finset.mem_image, true_and, true_implies]
        rfl
      rw [hsurj]
      exact ⟨fun hs => ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb => hb.2⟩
    by_cases hb : Function.Bijective f
    · rw [if_pos (hiff_bij.mpr hb), if_pos hb, one_mul]
    · rw [if_neg (mt hiff_bij.mp hb), if_neg hb, zero_mul]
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

/-! ### 2. Fast Pure-`ℕ` Binary-Tree Ryser Evaluator for Toeplitz Matrices -/

/-- Entry `(i, j)` of the Toeplitz matrix encoded by 0-indexed off-diagonal list `w`
(representing `π(d) = w[d] + 1`). -/
def toeplitzEntryList (w : List ℕ) (i j : ℕ) : ℕ :=
  if i = j then 1 else w.getD (natDist i j - 1) 0 + 1

/-- Add column `col` of the Toeplitz matrix `w` to row-sum list `rs` starting at row `i`. -/
def addToeplitzCol (w : List ℕ) (col : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, r :: rs => (r + toeplitzEntryList w i col) :: addToeplitzCol w col (i + 1) rs

/-- Pure-`ℕ` product of a list of natural numbers. -/
def listProdNat : List ℕ → ℕ
  | [] => 1
  | a :: l => a * listProdNat l

/-- Binary-tree Ryser traversal returning `(posSum, negSum) : ℕ × ℕ` in pure GMP `ℕ` arithmetic! -/
def ryserTreeNat (w : List ℕ) : ℕ → Bool → List ℕ → ℕ × ℕ
  | 0, signPos, rs =>
    let p := listProdNat rs
    if signPos then (p, 0) else (0, p)
  | j + 1, signPos, rs =>
    let (p0, n0) := ryserTreeNat w j (!signPos) rs
    let (p1, n1) := ryserTreeNat w j signPos (addToeplitzCol w j 0 rs)
    (p0 + p1, n0 + n1)

/-- Fast executable Ryser permanent for the `n × n` Toeplitz matrix given by 0-indexed list `w`. -/
def ryserToeplitzFast (n : ℕ) (w : List ℕ) : ℤ :=
  let (pos, neg) := ryserTreeNat w n true (List.replicate n 0)
  (pos : ℤ) - (neg : ℤ)

private lemma listProdNat_eq_prod {n : ℕ} (rs : List ℕ) (hlen : rs.length = n) :
    (listProdNat rs : ℤ) = ∏ i : Fin n, (rs.getD i.1 0 : ℤ) := by
  induction n generalizing rs with
  | zero =>
    cases rs with
    | nil => simp [listProdNat]
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases rs with
    | nil => simp at hlen
    | cons a l =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [listProdNat, Nat.cast_mul, Fin.prod_univ_succ, ih l hlen]
      simp [List.getD]

private lemma addToeplitzCol_length (w : List ℕ) (col i : ℕ) (rs : List ℕ) :
    (addToeplitzCol w col i rs).length = rs.length := by
  induction rs generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [addToeplitzCol, ih]

private lemma addToeplitzCol_getD (w : List ℕ) (col i : ℕ) (rs : List ℕ) (k : ℕ)
    (hk : k < rs.length) :
    (addToeplitzCol w col i rs).getD k 0 = rs.getD k 0 + toeplitzEntryList w (i + k) col := by
  induction rs generalizing i k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => simp [addToeplitzCol, List.getD]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      have h1 := ih (i + 1) k' hk
      have hidx : i + 1 + k' = i + (k' + 1) := by omega
      rw [hidx] at h1
      simpa [addToeplitzCol, List.getD] using h1

/-- Exact correspondence between `ryserTreeNat` and subset sums over `Finset (Fin n)`. -/
private lemma ryserTreeNat_spec {n : ℕ} (w : List ℕ) :
    ∀ (j : ℕ) (hj : j ≤ n) (signPos : Bool) (rs : List ℕ) (_hlen : rs.length = n),
      let res := ryserTreeNat w j signPos rs
      ((res.1 : ℤ) - (res.2 : ℤ)) =
        ∑ S ∈ (Finset.univ.filter (fun c : Fin n => c.1 < j)).powerset,
          (if (j - S.card) % 2 = 0 then (if signPos then (1 : ℤ) else -1)
           else (if signPos then -1 else 1)) *
          ∏ i : Fin n, ((rs.getD i.1 0 : ℤ) + ∑ c ∈ S, (toeplitzEntryList w i.1 c.1 : ℤ)) := by
  intro j
  induction j with
  | zero =>
    intro _ signPos rs hlen
    dsimp only [ryserTreeNat]
    have hfilt : Finset.univ.filter (fun c : Fin n => c.1 < 0) = ∅ := by
      ext c; simp
    rw [hfilt, Finset.powerset_empty, Finset.sum_singleton]
    simp only [Finset.card_empty, Nat.sub_zero, Nat.zero_mod, ↓reduceIte, Finset.sum_empty, add_zero]
    rw [← listProdNat_eq_prod rs hlen]
    cases signPos <;> simp
  | succ j' ih =>
    intro hj signPos rs hlen
    dsimp only [ryserTreeNat]
    have hj'_lt : j' < n := by omega
    let cj : Fin n := ⟨j', hj'_lt⟩
    let Uj : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.1 < j')
    have hcj_not : cj ∉ Uj := by simp [Uj, cj]
    have hfilt_succ : Finset.univ.filter (fun c : Fin n => c.1 < j' + 1) = insert cj Uj := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Uj, cj]
      constructor
      · intro h
        by_cases hEq : c.1 = j'
        · left; exact Fin.ext hEq
        · right; omega
      · rintro (rfl | h)
        · simp [cj]
        · omega
    rw [hfilt_succ, Finset.powerset_insert, Finset.sum_union]
    · have ih0 := ih (by omega) (!signPos) rs hlen
      have hlen1 : (addToeplitzCol w j' 0 rs).length = n := by
        rw [addToeplitzCol_length, hlen]
      have ih1 := ih (by omega) signPos (addToeplitzCol w j' 0 rs) hlen1
      -- First branch: S ∈ Uj.powerset (cj ∉ S)
      have hbr0 :
          ((ryserTreeNat w j' (!signPos) rs).1 : ℤ) - ((ryserTreeNat w j' (!signPos) rs).2 : ℤ) =
          ∑ S ∈ Uj.powerset,
            (if (j' + 1 - S.card) % 2 = 0 then (if signPos then (1 : ℤ) else -1)
             else (if signPos then -1 else 1)) *
            ∏ i : Fin n, ((rs.getD i.1 0 : ℤ) + ∑ c ∈ S, (toeplitzEntryList w i.1 c.1 : ℤ)) := by
        rw [ih0]
        apply Finset.sum_congr rfl; intro S hS
        have hScard : S.card ≤ j' := by
          have hle : S.card ≤ Uj.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          have hUj : Uj.card = j' := by
            calc Uj.card = (Finset.range j').card := by
                  refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
                  · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
                  · intro a _ b _ h; exact Fin.ext h
                  · intro k hk
                    have hklt : k < j' := Finset.mem_range.mp hk
                    exact ⟨⟨k, by omega⟩, by simp [Uj, hklt], rfl⟩
              _ = j' := Finset.card_range j'
          omega
        have hsub : j' + 1 - S.card = (j' - S.card) + 1 := by omega
        rw [hsub]
        by_cases he : (j' - S.card) % 2 = 0
        · cases signPos <;> simp [he, Nat.add_mod]
        · have h1 : (j' - S.card) % 2 = 1 := by omega
          cases signPos <;> simp [h1, Nat.add_mod]
      -- Second branch: S = insert cj T (T ∈ Uj.powerset)
      have hbr1 :
          ((ryserTreeNat w j' signPos (addToeplitzCol w j' 0 rs)).1 : ℤ) -
            ((ryserTreeNat w j' signPos (addToeplitzCol w j' 0 rs)).2 : ℤ) =
          ∑ S ∈ Uj.powerset.image (insert cj),
            (if (j' + 1 - S.card) % 2 = 0 then (if signPos then (1 : ℤ) else -1)
             else (if signPos then -1 else 1)) *
            ∏ i : Fin n, ((rs.getD i.1 0 : ℤ) + ∑ c ∈ S, (toeplitzEntryList w i.1 c.1 : ℤ)) := by
        rw [ih1, Finset.sum_image]
        · apply Finset.sum_congr rfl; intro T hT
          have hcjT : cj ∉ T := fun h => hcj_not (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem hcjT, Nat.add_sub_add_right]
          congr 1
          apply Finset.prod_congr rfl; intro i _
          have hi : i.1 < rs.length := by rw [hlen]; exact i.2
          rw [addToeplitzCol_getD w j' 0 rs i.1 hi, zero_add, Finset.sum_insert hcjT]
          push_cast; ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hc₁ : cj ∉ T₁ := fun h => hcj_not (Finset.mem_powerset.mp hT₁ h)
          have hc₂ : cj ∉ T₂ := fun h => hcj_not (Finset.mem_powerset.mp hT₂ h)
          ext x
          have hx := Finset.ext_iff.mp heq x
          by_cases hxc : x = cj
          · subst hxc; simp [hc₁, hc₂]
          · simpa [Finset.mem_insert, hxc] using hx
      rw [← hbr0, ← hbr1]
      push_cast; ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hcj_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self cj T))

/-- Exact equality between fast kernel `ryserToeplitzFast` and `(toeplitzMatrixNat (n := m + 1) π).permanent`. -/
theorem ryserToeplitzFast_eq_permanent {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ryserToeplitzFast (m + 1) (List.ofFn (fun d : Fin m => (π d).1)) =
      ((toeplitzMatrixNat (n := m + 1) π).permanent : ℤ) := by
  let w : List ℕ := List.ofFn (fun d : Fin m => (π d).1)
  have hlen : (List.replicate (m + 1) 0).length = m + 1 := List.length_replicate
  have hspec := ryserTreeNat_spec (n := m + 1) w (m + 1) (le_refl _) true (List.replicate (m + 1) 0) hlen
  have hfilt : Finset.univ.filter (fun c : Fin (m + 1) => c.1 < m + 1) = Finset.univ := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact c.2
  have hget0 : ∀ i : Fin (m + 1), (List.replicate (m + 1) 0).getD i.1 0 = 0 := by
    intro i; simp [List.getD, i.2]
  have hentry : ∀ i j : Fin (m + 1),
      (toeplitzEntryList w i.1 j.1 : ℤ) = ((toeplitzMatrixNat (n := m + 1) π i j : ℕ) : ℤ) := by
    intro i j
    unfold toeplitzEntryList toeplitzMatrixNat
    by_cases hij : i = j
    · subst hij; simp
    · have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [hne_val, hij, ↓reduceIte, ↓reduceDIte]
      have hpos : 0 < natDist i.1 j.1 := natDist_pos_of_ne hne_val
      have hlt : natDist i.1 j.1 - 1 < m := by
        unfold natDist; have hi := i.2; have hj := j.2; omega
      have hget : w.getD (natDist i.1 j.1 - 1) 0 = (π ⟨natDist i.1 j.1 - 1, hlt⟩).1 := by
        simp [List.getD, w, hlt]
      rw [hget]
  unfold ryserToeplitzFast
  dsimp only
  rw [hspec, hfilt]
  have hcast : ((toeplitzMatrixNat (n := m + 1) π).permanent : ℤ) =
      ((toeplitzMatrixNat (n := m + 1) π).map (Nat.cast : ℕ → ℤ)).permanent := by
    unfold Matrix.permanent
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl; intro i _; rfl
  rw [hcast, ← ryserPermMat_eq_permanent]
  unfold ryserPermMat
  have hpow : (Finset.univ : Finset (Fin (m + 1))).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  apply Finset.sum_congr rfl; intro S _
  simp only [↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  rw [hget0 i, Nat.cast_zero, zero_add]
  apply Finset.sum_congr rfl; intro j _
  exact hentry i j

/-! ### 2b. Zero-Duplication Pure-`ℕ` Kernel Evaluators (`ryserColsNat` & `ryserCol8Nat`) -/

/-- Elementwise addition of two `List ℕ` vectors. -/
def addVec : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | _, _ => []

/-- Precomputed `col`-th column of the Toeplitz matrix `w`. -/
def mkCol (w : List ℕ) (col : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, k + 1 => toeplitzEntryList w i col :: mkCol w col (i + 1) k

/-- Precomputed list of columns `j - 1, ..., 0`. -/
def mkCols (w : List ℕ) (n : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | j + 1 => mkCol w j 0 n :: mkCols w n j

/-- Single-`ℕ`-returning Ryser traversal (zero `Prod` duplication in call-by-name kernel reduction,
100% GMP `ℕ` arithmetic). -/
def ryserColsNat (wantPos : Bool) : List (List ℕ) → Bool → List ℕ → ℕ
  | [], signPos, rs => if signPos == wantPos then listProdNat rs else 0
  | [col], signPos, rs =>
    if signPos == wantPos then listProdNat (addVec rs col) else listProdNat rs
  | col :: cols, signPos, rs =>
    ryserColsNat wantPos cols (!signPos) rs +
    ryserColsNat wantPos cols signPos (addVec rs col)

/-- Pure-`ℕ` kernel checker `p0 ≤ perm(T(w))` using `ryserColsNat`. -/
def ryserLeCheck (n p0 : ℕ) (w : List ℕ) : Bool :=
  let cols := mkCols w n n
  let z := List.replicate n 0
  decide (p0 + ryserColsNat false cols true z ≤ ryserColsNat true cols true z)

private lemma addVec_mkCol (w : List ℕ) (col : ℕ) :
    ∀ (i : ℕ) (rs : List ℕ), addVec rs (mkCol w col i rs.length) = addToeplitzCol w col i rs := by
  intro i rs
  induction rs generalizing i with
  | nil => rfl
  | cons r rs' ih => simp [addVec, mkCol, addToeplitzCol, ih (i + 1)]

private lemma ryserColsNat_eq_ryserTreeNat (w : List ℕ) (n : ℕ) :
    ∀ (j : ℕ) (signPos : Bool) (rs : List ℕ), rs.length = n →
      ryserColsNat true (mkCols w n j) signPos rs = (ryserTreeNat w j signPos rs).1 ∧
      ryserColsNat false (mkCols w n j) signPos rs = (ryserTreeNat w j signPos rs).2 := by
  intro j
  induction j with
  | zero =>
    intro signPos rs _
    cases signPos <;> simp [mkCols, ryserColsNat, ryserTreeNat]
  | succ j' ih =>
    cases j' with
    | zero =>
      intro signPos rs hlen
      have hadd : addVec rs (mkCol w 0 0 n) = addToeplitzCol w 0 0 rs := by
        rw [← hlen]; exact addVec_mkCol w 0 0 rs
      cases signPos <;> simp [mkCols, ryserColsNat, ryserTreeNat, hadd]
    | succ j'' =>
      intro signPos rs hlen
      have hadd : addVec rs (mkCol w (j'' + 1) 0 n) = addToeplitzCol w (j'' + 1) 0 rs := by
        rw [← hlen]; exact addVec_mkCol w (j'' + 1) 0 rs
      have hlen1 : (addToeplitzCol w (j'' + 1) 0 rs).length = n := by
        rw [addToeplitzCol_length, hlen]
      have h0 := ih (!signPos) rs hlen
      have h1 := ih signPos (addToeplitzCol w (j'' + 1) 0 rs) hlen1
      simp only [mkCols, ryserColsNat, ryserTreeNat, hadd]
      simp only [mkCols, ryserTreeNat] at h0 h1
      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩

private lemma ryserToeplitzFast_eq_colsNat (n : ℕ) (w : List ℕ) :
    ryserToeplitzFast n w =
      (ryserColsNat true (mkCols w n n) true (List.replicate n 0) : ℤ) -
      (ryserColsNat false (mkCols w n n) true (List.replicate n 0) : ℤ) := by
  unfold ryserToeplitzFast
  have h := ryserColsNat_eq_ryserTreeNat w n n true (List.replicate n 0) List.length_replicate
  rw [h.1, h.2]

private lemma ryserLeCheck_sound (n p0 : ℕ) (w : List ℕ)
    (h : ryserLeCheck n p0 w = true) :
    (p0 : ℤ) ≤ ryserToeplitzFast n w := by
  rw [ryserToeplitzFast_eq_colsNat]
  unfold ryserLeCheck at h
  have hnat := of_decide_eq_true h
  omega

/-- Zero-list-allocation 8-entry column for `n = 8` in-kernel Ryser verification. -/
structure Col8 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ

def mkCol8 (w : List ℕ) (j : ℕ) : Col8 :=
  ⟨toeplitzEntryList w 0 j, toeplitzEntryList w 1 j, toeplitzEntryList w 2 j,
   toeplitzEntryList w 3 j, toeplitzEntryList w 4 j, toeplitzEntryList w 5 j,
   toeplitzEntryList w 6 j, toeplitzEntryList w 7 j⟩

def mkCols8 (w : List ℕ) : ℕ → List Col8
  | 0 => []
  | j + 1 => mkCol8 w j :: mkCols8 w j

def ryser8ColsFast (w : List ℕ) : List Col8 :=
  let d1 := w.getD 0 0 + 1
  let d2 := w.getD 1 0 + 1
  let d3 := w.getD 2 0 + 1
  let d4 := w.getD 3 0 + 1
  let d5 := w.getD 4 0 + 1
  let d6 := w.getD 5 0 + 1
  let d7 := w.getD 6 0 + 1
  [ ⟨d7, d6, d5, d4, d3, d2, d1, 1⟩,
    ⟨d6, d5, d4, d3, d2, d1, 1, d1⟩,
    ⟨d5, d4, d3, d2, d1, 1, d1, d2⟩,
    ⟨d4, d3, d2, d1, 1, d1, d2, d3⟩,
    ⟨d3, d2, d1, 1, d1, d2, d3, d4⟩,
    ⟨d2, d1, 1, d1, d2, d3, d4, d5⟩,
    ⟨d1, 1, d1, d2, d3, d4, d5, d6⟩,
    ⟨1, d1, d2, d3, d4, d5, d6, d7⟩ ]

/-- Zero-allocation single-`ℕ` Ryser traversal specialized to `n = 8`. -/
def ryserCol8Nat (wantPos : Bool) : List Col8 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], signPos, r0, r1, r2, r3, r4, r5, r6, r7 =>
    if signPos == wantPos then r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 else 0
  | [c], signPos, r0, r1, r2, r3, r4, r5, r6, r7 =>
    if signPos == wantPos then
      (r0 + c.c0) * (r1 + c.c1) * (r2 + c.c2) * (r3 + c.c3) *
      (r4 + c.c4) * (r5 + c.c5) * (r6 + c.c6) * (r7 + c.c7)
    else r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7
  | c :: cs, signPos, r0, r1, r2, r3, r4, r5, r6, r7 =>
    ryserCol8Nat wantPos cs (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 +
    ryserCol8Nat wantPos cs signPos
      (r0 + c.c0) (r1 + c.c1) (r2 + c.c2) (r3 + c.c3)
      (r4 + c.c4) (r5 + c.c5) (r6 + c.c6) (r7 + c.c7)

def ryser8LeCheck (p0 : ℕ) (w : List ℕ) : Bool :=
  let cols := ryser8ColsFast w
  decide (p0 + ryserCol8Nat false cols true 0 0 0 0 0 0 0 0 ≤
    ryserCol8Nat true cols true 0 0 0 0 0 0 0 0)

private lemma ryser8ColsFast_eq_mkCols8 (w : List ℕ) :
    ryser8ColsFast w = mkCols8 w 8 := rfl

private lemma listProdNat_8 (r0 r1 r2 r3 r4 r5 r6 r7 : ℕ) :
    listProdNat [r0, r1, r2, r3, r4, r5, r6, r7] = r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 := by
  simp only [listProdNat, mul_one]; ring

private lemma ryserCol8Nat_eq_ryserTreeNat (w : List ℕ) :
    ∀ (j : ℕ) (signPos : Bool) (r0 r1 r2 r3 r4 r5 r6 r7 : ℕ),
      ryserCol8Nat true (mkCols8 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7]).1 ∧
      ryserCol8Nat false (mkCols8 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7]).2 := by
  intro j
  induction j with
  | zero =>
    intro signPos r0 r1 r2 r3 r4 r5 r6 r7
    cases signPos <;> simp [mkCols8, ryserCol8Nat, ryserTreeNat, listProdNat_8]
  | succ j' ih =>
    cases j' with
    | zero =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7
      cases signPos <;> simp [mkCols8, mkCol8, ryserCol8Nat, ryserTreeNat, addToeplitzCol, listProdNat_8]
    | succ j'' =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7
      have h0 := ih (!signPos) r0 r1 r2 r3 r4 r5 r6 r7
      have h1 := ih signPos
        (r0 + (mkCol8 w (j'' + 1)).c0) (r1 + (mkCol8 w (j'' + 1)).c1)
        (r2 + (mkCol8 w (j'' + 1)).c2) (r3 + (mkCol8 w (j'' + 1)).c3)
        (r4 + (mkCol8 w (j'' + 1)).c4) (r5 + (mkCol8 w (j'' + 1)).c5)
        (r6 + (mkCol8 w (j'' + 1)).c6) (r7 + (mkCol8 w (j'' + 1)).c7)
      have hadd : addToeplitzCol w (j'' + 1) 0 [r0, r1, r2, r3, r4, r5, r6, r7] =
          [r0 + (mkCol8 w (j'' + 1)).c0, r1 + (mkCol8 w (j'' + 1)).c1,
           r2 + (mkCol8 w (j'' + 1)).c2, r3 + (mkCol8 w (j'' + 1)).c3,
           r4 + (mkCol8 w (j'' + 1)).c4, r5 + (mkCol8 w (j'' + 1)).c5,
           r6 + (mkCol8 w (j'' + 1)).c6, r7 + (mkCol8 w (j'' + 1)).c7] := rfl
      simp only [mkCols8, ryserCol8Nat, ryserTreeNat, hadd]
      simp only [mkCols8, ryserTreeNat] at h0 h1
      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩

private lemma ryserToeplitzFast_8_eq_col8Nat (w : List ℕ) :
    ryserToeplitzFast 8 w =
      (ryserCol8Nat true (ryser8ColsFast w) true 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol8Nat false (ryser8ColsFast w) true 0 0 0 0 0 0 0 0 : ℤ) := by
  unfold ryserToeplitzFast
  rw [ryser8ColsFast_eq_mkCols8]
  have h := ryserCol8Nat_eq_ryserTreeNat w 8 true 0 0 0 0 0 0 0 0
  have hrep : List.replicate 8 0 = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hrep, h.1, h.2]

private lemma ryser8LeCheck_sound (p0 : ℕ) (w : List ℕ)
    (h : ryser8LeCheck p0 w = true) :
    (p0 : ℤ) ≤ ryserToeplitzFast 8 w := by
  rw [ryserToeplitzFast_8_eq_col8Nat]
  unfold ryser8LeCheck at h
  have hnat := of_decide_eq_true h
  omega

/-! ### 3. Certified Rational Sinkhorn Lower Bound & Analytic Δ-Ball Elimination -/

private lemma exp_ge_one_add_div_pow16 {t : ℝ} (ht : 0 ≤ t) :
    (1 + t / 16) ^ 16 ≤ Real.exp t := by
  have h1 : 1 + t / 16 ≤ Real.exp (t / 16) := by
    linarith [Real.add_one_le_exp (t / 16)]
  have h2 := pow_le_pow_left₀ (by linarith) h1 16
  rw [← Real.exp_nat_mul] at h2
  have h16 : (16 : ℕ) * (t / 16) = t := by push_cast; ring
  rwa [h16] at h2

private lemma exp_four_ge_sixteen : (16 : ℝ) ≤ Real.exp 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 4
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  exact h2

/-- **15-Line Certified Rational Sinkhorn Capacity Lower Bound**:
Given ANY positive vector `dq` for `T0 m` (`m ≥ 1`) satisfying `(2*m)⁻¹ ≥ dq i / 16` and
`8 / (m + 1) ≤ dq i * 16`, let `s i = dq i * ∑ j, T0 m i j * dq j` and
`margin = ∑ i, (s i - 1) - 8 * ∑ i, |s i - 1|`. Then
`cap (T0 m) ≥ (∏ i, (dq i ^ 2)⁻¹) * Real.exp margin`. -/
theorem cap_T0_ge_of_approx {m : ℕ} (hm : 1 ≤ m) (dq : Fin (m + 1) → ℝ)
    (hdq_pos : ∀ i, 0 < dq i)
    (hlo : ∀ i, dq i / 16 ≤ (2 * (m : ℝ))⁻¹)
    (hhi : ∀ i, 8 / ((m + 1 : ℕ) : ℝ) ≤ dq i * 16) :
    (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
      Real.exp (∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
        8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|) ≤
      cap (T0 m) := by
  obtain ⟨d0, hd0⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm (m := m) 1) (toeplitzMatrix_pos 1)
  let s : Fin (m + 1) → ℝ := fun i => dq i * ∑ j : Fin (m + 1), T0 m i j * dq j
  let v : Fin (m + 1) → ℝ := fun i => Real.log (d0 i / dq i)
  have hv_abs : ∀ i : Fin (m + 1), |v i| ≤ 4 := by
    intro i
    have hge : Real.exp (-4) ≤ d0 i / dq i := by
      have hexp : Real.exp (-4) ≤ (16 : ℝ)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by norm_num) exp_four_ge_sixteen
      have hd_lb : (2 * (m : ℝ))⁻¹ ≤ d0 i := d_ge_inv_two_m hm 1 hd0 i
      have hdiv_lb : (16 : ℝ)⁻¹ ≤ d0 i / dq i := by
        rw [le_div_iff₀ (hdq_pos i)]
        have := hlo i
        linarith
      exact le_trans hexp hdiv_lb
    have hle : d0 i / dq i ≤ Real.exp 4 := by
      have hd_ub : d0 i < 8 / ((m + 1 : ℕ) : ℝ) := d_lt_eight_div_n hm 1 hd0 i
      have hdiv_ub : d0 i / dq i ≤ 16 := by
        rw [div_le_iff₀ (hdq_pos i)]
        linarith [hhi i]
      exact le_trans hdiv_ub exp_four_ge_sixteen
    rw [abs_le]
    have hpos_r : 0 < d0 i / dq i := div_pos (hd0.1 i) (hdq_pos i)
    constructor
    · have := Real.log_le_log (Real.exp_pos (-4)) hge
      rwa [Real.log_exp] at this
    · have := Real.log_le_log hpos_r hle
      rwa [Real.log_exp] at this
  -- ∑_{i, j} dq_i T0_{i,j} dq_j (1 + v_i + v_j) ≤ ∑_{i, j} d0_i T0_{i,j} d0_j = m + 1
  have hineq : ∑ i : Fin (m + 1), s i + 2 * ∑ i : Fin (m + 1), s i * v i ≤ ((m + 1 : ℕ) : ℝ) := by
    have h1 : ∀ i j : Fin (m + 1),
        dq i * T0 m i j * dq j * (1 + v i + v j) ≤ d0 i * T0 m i j * d0 j := by
      intro i j
      have hexp : Real.exp (v i + v j) = (d0 i / dq i) * (d0 j / dq j) := by
        rw [Real.exp_add, Real.exp_log (div_pos (hd0.1 i) (hdq_pos i)),
          Real.exp_log (div_pos (hd0.1 j) (hdq_pos j))]
      have hnn : 0 ≤ dq i * T0 m i j * dq j :=
        mul_nonneg (mul_nonneg (le_of_lt (hdq_pos i)) (le_of_lt (toeplitzMatrix_pos 1 i j)))
          (le_of_lt (hdq_pos j))
      have hle : 1 + v i + v j ≤ Real.exp (v i + v j) := by
        linarith [Real.add_one_le_exp (v i + v j)]
      calc dq i * T0 m i j * dq j * (1 + v i + v j)
          ≤ dq i * T0 m i j * dq j * Real.exp (v i + v j) := mul_le_mul_of_nonneg_left hle hnn
        _ = d0 i * T0 m i j * d0 j := by
            rw [hexp]; field_simp [ne_of_gt (hdq_pos i), ne_of_gt (hdq_pos j)]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => h1 i j))
    have hrhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d0 i * T0 m i j * d0 j = ((m + 1 : ℕ) : ℝ) := by
      have hrow : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), d0 i * T0 m i j * d0 j = 1 := fun i => by
        have h := hd0.2 i; rw [Finset.mul_sum] at h; simpa only [mul_assoc] using h
      simp [hrow]
    have hlhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), dq i * T0 m i j * dq j * (1 + v i + v j) =
        ∑ i : Fin (m + 1), s i + 2 * ∑ i : Fin (m + 1), s i * v i := by
      have hpt : ∀ i j : Fin (m + 1),
          dq i * T0 m i j * dq j * (1 + v i + v j) =
          dq i * T0 m i j * dq j + (dq i * T0 m i j * dq j) * v i + (dq i * T0 m i j * dq j) * v j := by
        intro i j; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have hA : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), dq i * T0 m i j * dq j = ∑ i, s i := by
        apply Finset.sum_congr rfl; intro i _; dsimp [s]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hB : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), dq i * T0 m i j * dq j * v i =
          ∑ i, s i * v i := by
        apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_mul]; congr 1
        dsimp [s]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hC : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), dq i * T0 m i j * dq j * v j =
          ∑ j, s j * v j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _; rw [← Finset.sum_mul]; congr 1
        dsimp [s]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        have hsym : T0 m i j = T0 m j i := toeplitzMatrix_symm (1 : Equiv.Perm (Fin m)) i j
        rw [hsym]; ring
      rw [hA, hB, hC]; ring
    linarith
  have hsum_v : ∑ i : Fin (m + 1), (s i - 1) - 8 * ∑ i : Fin (m + 1), |s i - 1| ≤
      -2 * ∑ i : Fin (m + 1), v i := by
    have hsplit : ∑ i : Fin (m + 1), s i * v i =
        ∑ i : Fin (m + 1), v i + ∑ i : Fin (m + 1), (s i - 1) * v i := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    have herr : -(4 * ∑ i : Fin (m + 1), |s i - 1|) ≤ ∑ i : Fin (m + 1), (s i - 1) * v i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro i _
      have hab := abs_mul (s i - 1) (v i)
      have hle : |(s i - 1) * v i| ≤ 4 * |s i - 1| := by
        rw [hab, mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_abs i) (abs_nonneg _)
      linarith [neg_abs_le ((s i - 1) * v i)]
    have hsum_s : ∑ i : Fin (m + 1), (s i - 1) = ∑ i : Fin (m + 1), s i - ((m + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    linarith
  have hcap_eq : cap (T0 m) = (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) * Real.exp (-2 * ∑ i : Fin (m + 1), v i) := by
    rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0]
    have hfac : ∀ i : Fin (m + 1), (d0 i ^ 2)⁻¹ = (dq i ^ 2)⁻¹ * Real.exp (-2 * v i) := by
      intro i
      have hexp : Real.exp (-2 * v i) = ((d0 i / dq i) ^ 2)⁻¹ := by
        have h1 : -2 * v i = -((2 : ℕ) * v i) := by push_cast; ring
        rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (div_pos (hd0.1 i) (hdq_pos i))]
      rw [hexp, div_pow, inv_div]
      field_simp [ne_of_gt (hd0.1 i), ne_of_gt (hdq_pos i)]
    simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hcap_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_v)
    (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (sq_nonneg _)))

/-- **Analytic Δ-Ball Elimination**:
Using `cap_T0_ge_of_approx`, `log_cap_ratio_ge_unconditional`, and `gurvits_perm_ge_cap`,
any `π` with `B < 2 * quadDisp π` is strictly eliminated whenever the rational bound holds! -/
theorem perm_gt_T0_of_ball {m : ℕ} (hm : 1 ≤ m) (B : ℕ) (dq : Fin (m + 1) → ℝ)
    (hdq_pos : ∀ i, 0 < dq i)
    (hlo : ∀ i, dq i / 16 ≤ (2 * (m : ℝ))⁻¹)
    (hhi : ∀ i, 8 / ((m + 1 : ℕ) : ℝ) ≤ dq i * 16)
    (ht_nn : 0 ≤ (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) +
      (∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
        8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|)))
    (hcert : ((T0Nat (m + 1)).permanent : ℝ) <
      ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
      (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
      (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) +
        (∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
          8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|)) / 16) ^ 16)
    (π : Equiv.Perm (Fin m)) (hB : (B : ℤ) < 2 * quadDisp π) :
    (T0Nat (m + 1)).permanent ≤ (toeplitzMatrixNat (n := m + 1) π).permanent := by
  have hcap0 := cap_T0_ge_of_approx hm dq hdq_pos hlo hhi
  have hlog := log_cap_ratio_ge_unconditional hm π
  have hgurv := gurvits_perm_ge_cap (A := toeplitzMatrix π)
    (fun i j => le_of_lt (toeplitzMatrix_pos π i j))
    (fun i => Finset.sum_pos (fun j _ => toeplitzMatrix_pos π i j) Finset.univ_nonempty)
  have hcap0_pos : 0 < cap (T0 m) := by
    obtain ⟨d0, hd0⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm (m := m) 1) (toeplitzMatrix_pos 1)
    rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm 1) (toeplitzMatrix_pos 1) hd0]
    exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd0.1 i)))
  have hcappi_pos : 0 < cap (toeplitzMatrix π) := by
    obtain ⟨d, hd⟩ := exists_sinkhorn_scaling (toeplitzMatrix_symm π) (toeplitzMatrix_pos π)
    rw [cap_eq_prod_inv_sq (toeplitzMatrix_symm π) (toeplitzMatrix_pos π) hd]
    exact Finset.prod_pos (fun i _ => inv_pos.mpr (sq_pos_of_pos (hd.1 i)))
  have hDelta_ge : ((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) ≤ (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) := by
    have hB1 : ((B + 1 : ℕ) : ℤ) ≤ 2 * quadDisp π := by omega
    have hB1R : ((B + 1 : ℕ) : ℝ) ≤ 2 * (quadDisp π : ℝ) := by exact_mod_cast hB1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    calc ((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2)
        ≤ (2 * (quadDisp π : ℝ)) / (4 * (m : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hB1R (by positivity)
      _ = (quadDisp π : ℝ) / (2 * (m : ℝ) ^ 2) := by ring
  have hcap_ratio : cap (T0 m) * Real.exp (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2)) ≤
      cap (toeplitzMatrix π) := by
    have hexp := Real.exp_le_exp.mpr (le_trans hDelta_ge hlog)
    rw [Real.exp_log (div_pos hcappi_pos hcap0_pos), le_div_iff₀ hcap0_pos] at hexp
    linarith
  let margin := ∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
    8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|
  have hcap_lb : (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
      (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) + margin) / 16) ^ 16 ≤ cap (toeplitzMatrix π) := by
    calc (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
            (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) + margin) / 16) ^ 16
        ≤ (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
            Real.exp (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) + margin) :=
          mul_le_mul_of_nonneg_left (exp_ge_one_add_div_pow16 ht_nn)
            (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (sq_nonneg _)))
      _ = ((∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) * Real.exp margin) *
            Real.exp (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ cap (T0 m) * Real.exp (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcap0 (le_of_lt (Real.exp_pos _))
      _ ≤ cap (toeplitzMatrix π) := hcap_ratio
  have hperm_lt : ((T0Nat (m + 1)).permanent : ℝ) < (toeplitzMatrix π).permanent := by
    have hfac_nn : 0 ≤ (Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by positivity
    calc ((T0Nat (m + 1)).permanent : ℝ)
        < ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
            (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
            (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) + margin) / 16) ^ 16 := hcert
      _ = ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
            ((∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
              (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) + margin) / 16) ^ 16) := mul_assoc _ _ _
      _ ≤ ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * cap (toeplitzMatrix π) :=
            mul_le_mul_of_nonneg_left hcap_lb hfac_nn
      _ ≤ (toeplitzMatrix π).permanent := hgurv
  rw [permanent_toeplitzMatrix_eq_cast] at hperm_lt
  exact Nat.cast_le.mp (le_of_lt hperm_lt)

/-! ### 4. Verified Pruned Δ-Ball Enumeration & Kernel Checker -/

/-- Quadratic displacement `∑ (l[i] - (idx + i))^2` of a 0-indexed list `l`. -/
def listQuadCost : ℕ → List ℕ → ℕ
  | _, [] => 0
  | idx, v :: rest => natDist v idx * natDist v idx + listQuadCost (idx + 1) rest

/-- Recursive generator of all permutations of `avail` of length `k` with `listQuadCost ≤ rem`. -/
def permsInBallAux : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _, _ => [[]]
  | k + 1, idx, rem, avail =>
    avail.flatMap fun v =>
      let cost := natDist v idx * natDist v idx
      if cost ≤ rem then
        (permsInBallAux k (idx + 1) (rem - cost) (avail.erase v)).map (v :: ·)
      else []

/-- All 0-indexed permutations of `{0, ..., m - 1}` with `2 * Δ(π) ≤ B`. -/
def permsInBall (m B : ℕ) : List (List ℕ) :=
  permsInBallAux m 0 B (List.range m)

/-- Kernel-decidable checker for all permutations inside the Δ-ball `2 * Δ(π) ≤ B`. -/
def ballCheck (m B : ℕ) (p0 : ℤ) : Bool :=
  (permsInBall m B).all (fun l => decide (p0 ≤ ryserToeplitzFast (m + 1) l))

private lemma mem_permsInBallAux :
    ∀ (k idx rem : ℕ) (avail l : List ℕ),
      l.length = k → l.Nodup → (∀ x ∈ l, x ∈ avail) → listQuadCost idx l ≤ rem →
      l ∈ permsInBallAux k idx rem avail := by
  intro k
  induction k with
  | zero =>
    intro idx rem avail l hlen _ _ _
    cases l with
    | nil => simp [permsInBallAux]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro idx rem avail l hlen hnodup hsub hcost
    cases l with
    | nil => simp at hlen
    | cons v rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hv_not, hrest_nodup⟩
      have hv_mem : v ∈ avail := hsub v List.mem_cons_self
      simp only [listQuadCost] at hcost
      have hcost_v : natDist v idx * natDist v idx ≤ rem := by omega
      have hcost_rest : listQuadCost (idx + 1) rest ≤ rem - natDist v idx * natDist v idx := by omega
      have hrest_sub : ∀ x ∈ rest, x ∈ avail.erase v := by
        intro x hx
        have hne : x ≠ v := fun h => hv_not (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem v hx))
      have hrest_mem := ih (idx + 1) (rem - natDist v idx * natDist v idx) (avail.erase v) rest
        hlen hrest_nodup hrest_sub hcost_rest
      simp only [permsInBallAux, List.mem_flatMap]
      refine ⟨v, hv_mem, ?_⟩
      simp only [hcost_v, ↓reduceIte, List.mem_map]
      exact ⟨rest, hrest_mem, rfl⟩

private lemma listQuadCost_ofFn {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (listQuadCost 0 (List.ofFn (fun d : Fin m => (π d).1)) : ℤ) = 2 * quadDisp π := by
  rw [two_mul_quadDisp_eq_sum_sq]
  have hgen : ∀ (k : ℕ) (hk : k ≤ m) (f : Fin k → ℕ) (idx : ℕ),
      (listQuadCost idx (List.ofFn f) : ℤ) =
        ∑ i : Fin k, ((f i : ℤ) - ((idx + i.1 : ℕ) : ℤ)) ^ 2 := by
    intro k
    induction k with
    | zero => intro _ f idx; simp [listQuadCost]
    | succ k' ih =>
      intro hk f idx
      rw [List.ofFn_succ, listQuadCost, Nat.cast_add, Fin.sum_univ_succ]
      have hih := ih (by omega) (fun i => f i.succ) (idx + 1)
      have h0 : ((natDist (f 0) idx * natDist (f 0) idx : ℕ) : ℤ) =
          ((f 0 : ℤ) - ((idx + 0 : ℕ) : ℤ)) ^ 2 := by
        unfold natDist
        by_cases h : idx ≤ f 0
        · have : f 0 - idx + (idx - f 0) = f 0 - idx := by omega
          rw [this, Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
        · have hle : f 0 ≤ idx := by omega
          have : f 0 - idx + (idx - f 0) = idx - f 0 := by omega
          rw [this, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
      rw [h0, hih]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      have hidx : idx + 1 + i.1 = idx + (i.1 + 1) := by omega
      simp [hidx]
  rw [hgen m (le_refl _) (fun d : Fin m => (π d).1) 0]
  apply Finset.sum_congr rfl; intro d _
  push_cast; ring

/-- Master reduction theorem for `OEIS_A374140_At (m + 1)`:
combines analytic Δ-ball elimination (`perm_gt_T0_of_ball`) with any sound kernel checker `check`. -/
theorem oeis_at_of_ballCheck_gen {m : ℕ} (hm : 1 ≤ m) (B : ℕ) (dq : Fin (m + 1) → ℝ)
    (hdq_pos : ∀ i, 0 < dq i)
    (hlo : ∀ i, dq i / 16 ≤ (2 * (m : ℝ))⁻¹)
    (hhi : ∀ i, 8 / ((m + 1 : ℕ) : ℝ) ≤ dq i * 16)
    (ht_nn : 0 ≤ (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) +
      (∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
        8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|)))
    (hcert : ((T0Nat (m + 1)).permanent : ℝ) <
      ((Nat.factorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
      (∏ i : Fin (m + 1), (dq i ^ 2)⁻¹) *
      (1 + (((B + 1 : ℕ) : ℝ) / (4 * (m : ℝ) ^ 2) +
        (∑ i : Fin (m + 1), (dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1) -
          8 * ∑ i : Fin (m + 1), |dq i * ∑ j : Fin (m + 1), T0 m i j * dq j - 1|)) / 16) ^ 16)
    (check : List ℕ → Bool)
    (hcheck : ∀ l, check l = true → ((T0Nat (m + 1)).permanent : ℤ) ≤ ryserToeplitzFast (m + 1) l)
    (hball : (permsInBall m B).all check = true) :
    OEIS_A374140_At (m + 1) := by
  change ∀ π : Equiv.Perm (Fin m), (T0Nat (m + 1)).permanent ≤ (toeplitzMatrixNat (n := m + 1) π).permanent
  intro π
  by_cases hB : (B : ℤ) < 2 * quadDisp π
  · exact perm_gt_T0_of_ball hm B dq hdq_pos hlo hhi ht_nn hcert π hB
  · push Not at hB
    let l : List ℕ := List.ofFn (fun d : Fin m => (π d).1)
    have hcost : listQuadCost 0 l ≤ B := by
      have h1 : (listQuadCost 0 l : ℤ) = 2 * quadDisp π := listQuadCost_ofFn π
      omega
    have hnodup : l.Nodup := by
      rw [List.nodup_ofFn]
      intro a b hab
      exact π.injective (Fin.ext hab)
    have hsub : ∀ x ∈ l, x ∈ List.range m := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨d, rfl⟩
      exact List.mem_range.mpr (π d).2
    have hmem : l ∈ permsInBall m B :=
      mem_permsInBallAux m 0 B (List.range m) l (List.length_ofFn) hnodup hsub hcost
    have hall := List.all_eq_true.mp hball l hmem
    have hle_int : ((T0Nat (m + 1)).permanent : ℤ) ≤ ryserToeplitzFast (m + 1) l := hcheck l hall
    rw [ryserToeplitzFast_eq_permanent π] at hle_int
    exact Int.ofNat_le.mp hle_int

/-! ### 5. Exact In-Kernel Verification for `n = 5, 6, 7, 8` -/

private lemma T0Nat_perm_eq_ryser (m : ℕ) :
    ((T0Nat (m + 1)).permanent : ℤ) = ryserToeplitzFast (m + 1) (List.range m) := by
  have hid_eq : List.range m = List.ofFn (fun d : Fin m => ((1 : Equiv.Perm (Fin m)) d).1) := by
    apply List.ext_getElem <;> simp
  rw [hid_eq, ryserToeplitzFast_eq_permanent (1 : Equiv.Perm (Fin m))]

/-- Exact permanent of `T₀` for `n = 5`: `2083`. -/
theorem T0Nat_perm_5 : (T0Nat 5).permanent = 2083 := by
  have h := T0Nat_perm_eq_ryser 4
  rw [ryserToeplitzFast_eq_colsNat] at h
  have hr : ((ryserColsNat true (mkCols (List.range 4) 5 5) true (List.replicate 5 0) : ℤ) -
      (ryserColsNat false (mkCols (List.range 4) 5 5) true (List.replicate 5 0) : ℤ)) = 2083 := by decide
  exact Int.ofNat.inj (h.trans hr)

/-- Exact permanent of `T₀` for `n = 6`: `55482`. -/
theorem T0Nat_perm_6 : (T0Nat 6).permanent = 55482 := by
  have h := T0Nat_perm_eq_ryser 5
  rw [ryserToeplitzFast_eq_colsNat] at h
  have hr : ((ryserColsNat true (mkCols (List.range 5) 6 6) true (List.replicate 6 0) : ℤ) -
      (ryserColsNat false (mkCols (List.range 5) 6 6) true (List.replicate 6 0) : ℤ)) = 55482 := by decide
  exact Int.ofNat.inj (h.trans hr)

/-- Exact permanent of `T₀` for `n = 7`: `2063149`. -/
theorem T0Nat_perm_7 : (T0Nat 7).permanent = 2063149 := by
  have h := T0Nat_perm_eq_ryser 6
  rw [ryserToeplitzFast_eq_colsNat] at h
  have hr : ((ryserColsNat true (mkCols (List.range 6) 7 7) true (List.replicate 7 0) : ℤ) -
      (ryserColsNat false (mkCols (List.range 6) 7 7) true (List.replicate 7 0) : ℤ)) = 2063149 := by decide
  exact Int.ofNat.inj (h.trans hr)

/-- Exact permanent of `T₀` for `n = 8`: `102176977`. -/
theorem T0Nat_perm_8 : (T0Nat 8).permanent = 102176977 := by
  have h := T0Nat_perm_eq_ryser 7
  rw [ryserToeplitzFast_8_eq_col8Nat] at h
  have hr : ((ryserCol8Nat true (ryser8ColsFast (List.range 7)) true 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol8Nat false (ryser8ColsFast (List.range 7)) true 0 0 0 0 0 0 0 0 : ℤ)) = 102176977 := by decide
  exact Int.ofNat.inj (h.trans hr)

/-- **In-kernel proof of `OEIS_A374140_At 5`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_5 : OEIS_A374140_At 5 := by
  let dq : Fin 5 → ℝ := ![267893/1000000, 377906/1000000, 440868/1000000, 377906/1000000, 267893/1000000]
  refine oeis_at_of_ballCheck_gen (m := 4) (by omega) 6 dq ?_ ?_ ?_ ?_ ?_ (ryserLeCheck 5 2083)
    (fun l hl => by rw [T0Nat_perm_5]; exact ryserLeCheck_sound 5 2083 l hl) (by decide)
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (4 + 1)).permanent = 2083 from T0Nat_perm_5]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

/-- **In-kernel proof of `OEIS_A374140_At 6`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_6 : OEIS_A374140_At 6 := by
  let dq : Fin 6 → ℝ := ![216211/1000000, 296372/1000000, 369199/1000000, 369199/1000000, 296372/1000000, 216211/1000000]
  refine oeis_at_of_ballCheck_gen (m := 5) (by omega) 11 dq ?_ ?_ ?_ ?_ ?_ (ryserLeCheck 6 55482)
    (fun l hl => by rw [T0Nat_perm_6]; exact ryserLeCheck_sound 6 55482 l hl) (by decide)
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (5 + 1)).permanent = 55482 from T0Nat_perm_6]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

set_option maxHeartbeats 800000 in
private lemma ballCheck_7 : (permsInBall 6 18).all (ryserLeCheck 7 2063149) = true := by decide

set_option maxHeartbeats 400000 in
/-- **In-kernel proof of `OEIS_A374140_At 7`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_7 : OEIS_A374140_At 7 := by
  let dq : Fin 7 → ℝ := ![180755/1000000, 239860/1000000, 303904/1000000, 334828/1000000, 303904/1000000, 239860/1000000, 180755/1000000]
  refine oeis_at_of_ballCheck_gen (m := 6) (by omega) 18 dq ?_ ?_ ?_ ?_ ?_ (ryserLeCheck 7 2063149)
    (fun l hl => by rw [T0Nat_perm_7]; exact ryserLeCheck_sound 7 2063149 l hl) ballCheck_7
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (6 + 1)).permanent = 2063149 from T0Nat_perm_7]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

/-- Chunked `ballCheck` for one initial element `v` using an arbitrary Boolean predicate `check`. -/
def ballCheckHead (m B : ℕ) (check : List ℕ → Bool) (v : ℕ) : Bool :=
  let cost := natDist v 0 * natDist v 0
  if cost ≤ B then
    ((permsInBallAux (m - 1) 1 (B - cost) ((List.range m).erase v)).map (v :: ·)).all check
  else true

private lemma ballCheck_of_heads (m B : ℕ) (check : List ℕ → Bool) (hm : 1 ≤ m)
    (h : ∀ v ∈ List.range m, ballCheckHead m B check v = true) :
    (permsInBall m B).all check = true := by
  unfold permsInBall
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [permsInBallAux, List.all_eq_true]
  intro l hl
  rw [List.mem_flatMap] at hl
  rcases hl with ⟨v, hv, hlv⟩
  have hv_ok := h v hv
  unfold ballCheckHead at hv_ok
  dsimp only at hlv hv_ok
  split_ifs at hlv hv_ok with hc
  · rw [Nat.succ_sub_one] at hv_ok
    exact List.all_eq_true.mp hv_ok l hlv
  · simp at hlv

/-- Second-digit chunked `ballCheck` for `(v1, v2)` (keeps every `n = 8` kernel check ≤ 89 perms). -/
def ballCheckHead2 (m B : ℕ) (check : List ℕ → Bool) (v1 v2 : ℕ) : Bool :=
  let c1 := natDist v1 0 * natDist v1 0
  if c1 ≤ B then
    let c2 := natDist v2 1 * natDist v2 1
    if c2 ≤ B - c1 then
      ((permsInBallAux (m - 2) 2 (B - c1 - c2) (((List.range m).erase v1).erase v2)).map
        (fun rest => v1 :: v2 :: rest)).all check
    else true
  else true

private lemma ballCheckHead_of_head2 (m B : ℕ) (check : List ℕ → Bool) (hm : 2 ≤ m) (v1 : ℕ)
    (h : ∀ v2 ∈ (List.range m).erase v1, ballCheckHead2 m B check v1 v2 = true) :
    ballCheckHead m B check v1 = true := by
  unfold ballCheckHead
  dsimp only
  split_ifs with hc1
  · obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
    have hk2 : k = m - 2 := by omega
    rw [hk, permsInBallAux, List.all_eq_true]
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨tail, htail, rfl⟩
    rw [List.mem_flatMap] at htail
    rcases htail with ⟨v2, hv2, hrest⟩
    have hv2_ok := h v2 hv2
    unfold ballCheckHead2 at hv2_ok
    dsimp only at hv2_ok hrest
    rw [if_pos hc1] at hv2_ok
    split_ifs at hrest hv2_ok with hc2
    · rw [List.mem_map] at hrest
      rcases hrest with ⟨r, hr, rfl⟩
      rw [hk2] at hr
      exact List.all_eq_true.mp hv2_ok (v1 :: v2 :: r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    · simp at hrest
  · rfl

set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_0_1 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 1 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_0_2 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 2 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_0_3 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 3 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_0_4 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 4 = true := by decide
private lemma ballCheckHead2_7_0_5 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 5 = true := by decide
private lemma ballCheckHead2_7_0_6 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 0 6 = true := by decide

private lemma ballCheckHead_7_0 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 0 = true := by
  apply ballCheckHead_of_head2 7 27 (ryser8LeCheck 102176977) (by omega) 0
  intro v2 hv2
  have hv2lt : v2 < 7 := List.mem_range.mp (List.mem_of_mem_erase hv2)
  have hv2ne : v2 ≠ 0 := by
    have hnd : (List.range 7).Nodup := List.nodup_range
    exact (List.Nodup.mem_erase_iff hnd).mp hv2 |>.1
  interval_cases v2
  · exact absurd rfl hv2ne
  · exact ballCheckHead2_7_0_1
  · exact ballCheckHead2_7_0_2
  · exact ballCheckHead2_7_0_3
  · exact ballCheckHead2_7_0_4
  · exact ballCheckHead2_7_0_5
  · exact ballCheckHead2_7_0_6

set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_1_0 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_1_2 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 2 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_1_3 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 3 = true := by decide
private lemma ballCheckHead2_7_1_4 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 4 = true := by decide
private lemma ballCheckHead2_7_1_5 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 5 = true := by decide
private lemma ballCheckHead2_7_1_6 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 1 6 = true := by decide

private lemma ballCheckHead_7_1 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 1 = true := by
  apply ballCheckHead_of_head2 7 27 (ryser8LeCheck 102176977) (by omega) 1
  intro v2 hv2
  have hv2lt : v2 < 7 := List.mem_range.mp (List.mem_of_mem_erase hv2)
  have hv2ne : v2 ≠ 1 := by
    have hnd : (List.range 7).Nodup := List.nodup_range
    exact (List.Nodup.mem_erase_iff hnd).mp hv2 |>.1
  interval_cases v2
  · exact ballCheckHead2_7_1_0
  · exact absurd rfl hv2ne
  · exact ballCheckHead2_7_1_2
  · exact ballCheckHead2_7_1_3
  · exact ballCheckHead2_7_1_4
  · exact ballCheckHead2_7_1_5
  · exact ballCheckHead2_7_1_6

set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_2_0 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 0 = true := by decide
set_option maxHeartbeats 800000 in
private lemma ballCheckHead2_7_2_1 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 1 = true := by decide
private lemma ballCheckHead2_7_2_3 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 3 = true := by decide
private lemma ballCheckHead2_7_2_4 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 4 = true := by decide
private lemma ballCheckHead2_7_2_5 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 5 = true := by decide
private lemma ballCheckHead2_7_2_6 : ballCheckHead2 7 27 (ryser8LeCheck 102176977) 2 6 = true := by decide

private lemma ballCheckHead_7_2 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 2 = true := by
  apply ballCheckHead_of_head2 7 27 (ryser8LeCheck 102176977) (by omega) 2
  intro v2 hv2
  have hv2lt : v2 < 7 := List.mem_range.mp (List.mem_of_mem_erase hv2)
  have hv2ne : v2 ≠ 2 := by
    have hnd : (List.range 7).Nodup := List.nodup_range
    exact (List.Nodup.mem_erase_iff hnd).mp hv2 |>.1
  interval_cases v2
  · exact ballCheckHead2_7_2_0
  · exact ballCheckHead2_7_2_1
  · exact absurd rfl hv2ne
  · exact ballCheckHead2_7_2_3
  · exact ballCheckHead2_7_2_4
  · exact ballCheckHead2_7_2_5
  · exact ballCheckHead2_7_2_6

set_option maxHeartbeats 800000 in
private lemma ballCheckHead_7_3 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 3 = true := by decide
private lemma ballCheckHead_7_4 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 4 = true := by decide
private lemma ballCheckHead_7_5 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 5 = true := by decide
private lemma ballCheckHead_7_6 : ballCheckHead 7 27 (ryser8LeCheck 102176977) 6 = true := by decide

set_option maxHeartbeats 600000 in
/-- **In-kernel proof of `OEIS_A374140_At 8`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_8 : OEIS_A374140_At 8 := by
  let dq : Fin 8 → ℝ := ![155103/1000000, 199821/1000000, 251972/1000000, 291994/1000000, 291994/1000000, 251972/1000000, 199821/1000000, 155103/1000000]
  have hball8 : (permsInBall 7 27).all (ryser8LeCheck 102176977) = true := by
    apply ballCheck_of_heads 7 27 (ryser8LeCheck 102176977) (by omega)
    intro v hv
    have hvlt : v < 7 := List.mem_range.mp hv
    interval_cases v
    · exact ballCheckHead_7_0
    · exact ballCheckHead_7_1
    · exact ballCheckHead_7_2
    · exact ballCheckHead_7_3
    · exact ballCheckHead_7_4
    · exact ballCheckHead_7_5
    · exact ballCheckHead_7_6
  refine oeis_at_of_ballCheck_gen (m := 7) (by omega) 27 dq ?_ ?_ ?_ ?_ ?_ (ryser8LeCheck 102176977)
    (fun l hl => by rw [T0Nat_perm_8]; exact ryser8LeCheck_sound 102176977 l hl) hball8
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (7 + 1)).permanent = 102176977 from T0Nat_perm_8]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

/-- **Combined Small-Sizes Theorem**:
OEIS A374140 holds unconditionally for ALL `1 ≤ n ≤ 8` (100% kernel-verified, zero `native_decide`). -/
theorem oeis_a374140_small_n : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → OEIS_A374140_At n := by
  intro n h1 h8
  interval_cases n
  · exact oeis_a374140_at_1
  · exact oeis_a374140_at_2
  · exact oeis_a374140_at_3
  · exact oeis_a374140_at_4
  · exact oeis_a374140_at_5
  · exact oeis_a374140_at_6
  · exact oeis_a374140_at_7
  · exact oeis_a374140_at_8

end ToeplitzPerm
