import ToeplitzPerm.SmallCases

/-!
# Extension Infrastructure for In-Kernel Verification at `n = 9, 10`

* `ryserCol9Nat`, `ryserCol10Nat`: allocation-free pure-`ℕ` Ryser traversals specialized to
  `n = 9, 10`, proved equal to `ryserTreeNat` (hence to the permanent).
* `ballChunk`, `ballCheck_of_chunks`, `all_of_chunks`: a prefix-chunked version of the Δ-ball
  enumeration of `SmallCases.lean`, so that the kernel check can be split into many independent
  `decide` lemmas (possibly in different files).

No `sorry`, no `native_decide`, no new axioms.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- Zero-list-allocation 9-entry column for `n = 9` in-kernel Ryser verification. -/
structure Col9 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ

def mkCol9 (w : List ℕ) (j : ℕ) : Col9 :=
  ⟨toeplitzEntryList w 0 j, toeplitzEntryList w 1 j, toeplitzEntryList w 2 j, toeplitzEntryList w 3 j, toeplitzEntryList w 4 j, toeplitzEntryList w 5 j, toeplitzEntryList w 6 j, toeplitzEntryList w 7 j, toeplitzEntryList w 8 j⟩

def mkCols9 (w : List ℕ) : ℕ → List Col9
  | 0 => []
  | j + 1 => mkCol9 w j :: mkCols9 w j

/-- Explicit columns `8, …, 0` of the `9 × 9` Toeplitz matrix (shared entries). -/
def ryser9ColsFast (w : List ℕ) : List Col9 :=
  let d1 := w.getD 0 0 + 1
  let d2 := w.getD 1 0 + 1
  let d3 := w.getD 2 0 + 1
  let d4 := w.getD 3 0 + 1
  let d5 := w.getD 4 0 + 1
  let d6 := w.getD 5 0 + 1
  let d7 := w.getD 6 0 + 1
  let d8 := w.getD 7 0 + 1
  [ ⟨d8, d7, d6, d5, d4, d3, d2, d1, 1⟩,
    ⟨d7, d6, d5, d4, d3, d2, d1, 1, d1⟩,
    ⟨d6, d5, d4, d3, d2, d1, 1, d1, d2⟩,
    ⟨d5, d4, d3, d2, d1, 1, d1, d2, d3⟩,
    ⟨d4, d3, d2, d1, 1, d1, d2, d3, d4⟩,
    ⟨d3, d2, d1, 1, d1, d2, d3, d4, d5⟩,
    ⟨d2, d1, 1, d1, d2, d3, d4, d5, d6⟩,
    ⟨d1, 1, d1, d2, d3, d4, d5, d6, d7⟩,
    ⟨1, d1, d2, d3, d4, d5, d6, d7, d8⟩ ]

/-- Zero-allocation single-`ℕ` Ryser traversal specialized to `n = 9`. -/
def ryserCol9Nat (wantPos : Bool) : List Col9 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8 =>
    if signPos == wantPos then r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 else 0
  | [c], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8 =>
    if signPos == wantPos then
      (r0 + c.c0) * (r1 + c.c1) * (r2 + c.c2) * (r3 + c.c3) * (r4 + c.c4) * (r5 + c.c5) * (r6 + c.c6) * (r7 + c.c7) * (r8 + c.c8)
    else r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8
  | c :: cs, signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8 =>
    ryserCol9Nat wantPos cs (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8 +
    ryserCol9Nat wantPos cs signPos
      (r0 + c.c0) (r1 + c.c1) (r2 + c.c2) (r3 + c.c3) (r4 + c.c4) (r5 + c.c5) (r6 + c.c6) (r7 + c.c7) (r8 + c.c8)

def ryser9LeCheck (p0 : ℕ) (w : List ℕ) : Bool :=
  let cols := ryser9ColsFast w
  decide (p0 + ryserCol9Nat false cols true 0 0 0 0 0 0 0 0 0 ≤
    ryserCol9Nat true cols true 0 0 0 0 0 0 0 0 0)

lemma ryser9ColsFast_eq_mkCols9 (w : List ℕ) :
    ryser9ColsFast w = mkCols9 w 9 := rfl

lemma listProdNat_9 (r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ) :
    listProdNat [r0, r1, r2, r3, r4, r5, r6, r7, r8] = r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 := by
  simp only [listProdNat, mul_one]; ring

lemma ryserCol9Nat_eq_ryserTreeNat (w : List ℕ) :
    ∀ (j : ℕ) (signPos : Bool) (r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ),
      ryserCol9Nat true (mkCols9 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8]).1 ∧
      ryserCol9Nat false (mkCols9 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8]).2 := by
  intro j
  induction j with
  | zero =>
    intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8
    cases signPos <;> simp [mkCols9, ryserCol9Nat, ryserTreeNat, listProdNat_9]
  | succ j' ih =>
    cases j' with
    | zero =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8
      cases signPos <;> simp [mkCols9, mkCol9, ryserCol9Nat, ryserTreeNat, addToeplitzCol, listProdNat_9]
    | succ j'' =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8
      have h0 := ih (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8
      have h1 := ih signPos
        (r0 + (mkCol9 w (j'' + 1)).c0) (r1 + (mkCol9 w (j'' + 1)).c1) (r2 + (mkCol9 w (j'' + 1)).c2) (r3 + (mkCol9 w (j'' + 1)).c3) (r4 + (mkCol9 w (j'' + 1)).c4) (r5 + (mkCol9 w (j'' + 1)).c5) (r6 + (mkCol9 w (j'' + 1)).c6) (r7 + (mkCol9 w (j'' + 1)).c7) (r8 + (mkCol9 w (j'' + 1)).c8)
      have hadd : addToeplitzCol w (j'' + 1) 0 [r0, r1, r2, r3, r4, r5, r6, r7, r8] =
          [r0 + (mkCol9 w (j'' + 1)).c0, r1 + (mkCol9 w (j'' + 1)).c1, r2 + (mkCol9 w (j'' + 1)).c2, r3 + (mkCol9 w (j'' + 1)).c3, r4 + (mkCol9 w (j'' + 1)).c4, r5 + (mkCol9 w (j'' + 1)).c5, r6 + (mkCol9 w (j'' + 1)).c6, r7 + (mkCol9 w (j'' + 1)).c7, r8 + (mkCol9 w (j'' + 1)).c8] := rfl
      simp only [mkCols9, ryserCol9Nat, ryserTreeNat, hadd]
      simp only [mkCols9, ryserTreeNat] at h0 h1
      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩

lemma ryserToeplitzFast_9_eq_col9Nat (w : List ℕ) :
    ryserToeplitzFast 9 w =
      (ryserCol9Nat true (ryser9ColsFast w) true 0 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol9Nat false (ryser9ColsFast w) true 0 0 0 0 0 0 0 0 0 : ℤ) := by
  unfold ryserToeplitzFast
  rw [ryser9ColsFast_eq_mkCols9]
  have h := ryserCol9Nat_eq_ryserTreeNat w 9 true 0 0 0 0 0 0 0 0 0
  have hrep : List.replicate 9 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hrep, h.1, h.2]

lemma ryser9LeCheck_sound (p0 : ℕ) (w : List ℕ)
    (h : ryser9LeCheck p0 w = true) :
    (p0 : ℤ) ≤ ryserToeplitzFast 9 w := by
  rw [ryserToeplitzFast_9_eq_col9Nat]
  unfold ryser9LeCheck at h
  have hnat := of_decide_eq_true h
  omega

/-- Zero-list-allocation 10-entry column for `n = 10` in-kernel Ryser verification. -/
structure Col10 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ

def mkCol10 (w : List ℕ) (j : ℕ) : Col10 :=
  ⟨toeplitzEntryList w 0 j, toeplitzEntryList w 1 j, toeplitzEntryList w 2 j, toeplitzEntryList w 3 j, toeplitzEntryList w 4 j, toeplitzEntryList w 5 j, toeplitzEntryList w 6 j, toeplitzEntryList w 7 j, toeplitzEntryList w 8 j, toeplitzEntryList w 9 j⟩

def mkCols10 (w : List ℕ) : ℕ → List Col10
  | 0 => []
  | j + 1 => mkCol10 w j :: mkCols10 w j

/-- Explicit columns `9, …, 0` of the `10 × 10` Toeplitz matrix (shared entries). -/
def ryser10ColsFast (w : List ℕ) : List Col10 :=
  let d1 := w.getD 0 0 + 1
  let d2 := w.getD 1 0 + 1
  let d3 := w.getD 2 0 + 1
  let d4 := w.getD 3 0 + 1
  let d5 := w.getD 4 0 + 1
  let d6 := w.getD 5 0 + 1
  let d7 := w.getD 6 0 + 1
  let d8 := w.getD 7 0 + 1
  let d9 := w.getD 8 0 + 1
  [ ⟨d9, d8, d7, d6, d5, d4, d3, d2, d1, 1⟩,
    ⟨d8, d7, d6, d5, d4, d3, d2, d1, 1, d1⟩,
    ⟨d7, d6, d5, d4, d3, d2, d1, 1, d1, d2⟩,
    ⟨d6, d5, d4, d3, d2, d1, 1, d1, d2, d3⟩,
    ⟨d5, d4, d3, d2, d1, 1, d1, d2, d3, d4⟩,
    ⟨d4, d3, d2, d1, 1, d1, d2, d3, d4, d5⟩,
    ⟨d3, d2, d1, 1, d1, d2, d3, d4, d5, d6⟩,
    ⟨d2, d1, 1, d1, d2, d3, d4, d5, d6, d7⟩,
    ⟨d1, 1, d1, d2, d3, d4, d5, d6, d7, d8⟩,
    ⟨1, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ ]

/-- Zero-allocation single-`ℕ` Ryser traversal specialized to `n = 10`. -/
def ryserCol10Nat (wantPos : Bool) : List Col10 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9 =>
    if signPos == wantPos then r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 else 0
  | [c], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9 =>
    if signPos == wantPos then
      (r0 + c.c0) * (r1 + c.c1) * (r2 + c.c2) * (r3 + c.c3) * (r4 + c.c4) * (r5 + c.c5) * (r6 + c.c6) * (r7 + c.c7) * (r8 + c.c8) * (r9 + c.c9)
    else r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9
  | c :: cs, signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9 =>
    ryserCol10Nat wantPos cs (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 +
    ryserCol10Nat wantPos cs signPos
      (r0 + c.c0) (r1 + c.c1) (r2 + c.c2) (r3 + c.c3) (r4 + c.c4) (r5 + c.c5) (r6 + c.c6) (r7 + c.c7) (r8 + c.c8) (r9 + c.c9)

def ryser10LeCheck (p0 : ℕ) (w : List ℕ) : Bool :=
  let cols := ryser10ColsFast w
  decide (p0 + ryserCol10Nat false cols true 0 0 0 0 0 0 0 0 0 0 ≤
    ryserCol10Nat true cols true 0 0 0 0 0 0 0 0 0 0)

lemma ryser10ColsFast_eq_mkCols10 (w : List ℕ) :
    ryser10ColsFast w = mkCols10 w 10 := rfl

lemma listProdNat_10 (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : ℕ) :
    listProdNat [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] = r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 := by
  simp only [listProdNat, mul_one]; ring

lemma ryserCol10Nat_eq_ryserTreeNat (w : List ℕ) :
    ∀ (j : ℕ) (signPos : Bool) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : ℕ),
      ryserCol10Nat true (mkCols10 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]).1 ∧
      ryserCol10Nat false (mkCols10 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]).2 := by
  intro j
  induction j with
  | zero =>
    intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
    cases signPos <;> simp [mkCols10, ryserCol10Nat, ryserTreeNat, listProdNat_10]
  | succ j' ih =>
    cases j' with
    | zero =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
      cases signPos <;> simp [mkCols10, mkCol10, ryserCol10Nat, ryserTreeNat, addToeplitzCol, listProdNat_10]
    | succ j'' =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
      have h0 := ih (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
      have h1 := ih signPos
        (r0 + (mkCol10 w (j'' + 1)).c0) (r1 + (mkCol10 w (j'' + 1)).c1) (r2 + (mkCol10 w (j'' + 1)).c2) (r3 + (mkCol10 w (j'' + 1)).c3) (r4 + (mkCol10 w (j'' + 1)).c4) (r5 + (mkCol10 w (j'' + 1)).c5) (r6 + (mkCol10 w (j'' + 1)).c6) (r7 + (mkCol10 w (j'' + 1)).c7) (r8 + (mkCol10 w (j'' + 1)).c8) (r9 + (mkCol10 w (j'' + 1)).c9)
      have hadd : addToeplitzCol w (j'' + 1) 0 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] =
          [r0 + (mkCol10 w (j'' + 1)).c0, r1 + (mkCol10 w (j'' + 1)).c1, r2 + (mkCol10 w (j'' + 1)).c2, r3 + (mkCol10 w (j'' + 1)).c3, r4 + (mkCol10 w (j'' + 1)).c4, r5 + (mkCol10 w (j'' + 1)).c5, r6 + (mkCol10 w (j'' + 1)).c6, r7 + (mkCol10 w (j'' + 1)).c7, r8 + (mkCol10 w (j'' + 1)).c8, r9 + (mkCol10 w (j'' + 1)).c9] := rfl
      simp only [mkCols10, ryserCol10Nat, ryserTreeNat, hadd]
      simp only [mkCols10, ryserTreeNat] at h0 h1
      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩

lemma ryserToeplitzFast_10_eq_col10Nat (w : List ℕ) :
    ryserToeplitzFast 10 w =
      (ryserCol10Nat true (ryser10ColsFast w) true 0 0 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol10Nat false (ryser10ColsFast w) true 0 0 0 0 0 0 0 0 0 0 : ℤ) := by
  unfold ryserToeplitzFast
  rw [ryser10ColsFast_eq_mkCols10]
  have h := ryserCol10Nat_eq_ryserTreeNat w 10 true 0 0 0 0 0 0 0 0 0 0
  have hrep : List.replicate 10 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hrep, h.1, h.2]

lemma ryser10LeCheck_sound (p0 : ℕ) (w : List ℕ)
    (h : ryser10LeCheck p0 w = true) :
    (p0 : ℤ) ≤ ryserToeplitzFast 10 w := by
  rw [ryserToeplitzFast_10_eq_col10Nat]
  unfold ryser10LeCheck at h
  have hnat := of_decide_eq_true h
  omega

/-! ### Prefix-chunked Δ-ball enumeration -/

lemma listQuadCost_append : ∀ (idx : ℕ) (a b : List ℕ),
    listQuadCost idx (a ++ b) = listQuadCost idx a + listQuadCost (idx + a.length) b := by
  intro idx a
  induction a generalizing idx with
  | nil => intro b; simp [listQuadCost]
  | cons v rest ih =>
    intro b
    simp only [List.cons_append, listQuadCost, ih (idx + 1), List.length_cons]
    have : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
    rw [this]; omega

/-- Both directions of membership in `permsInBallAux` (for duplicate-free `avail`). -/
lemma mem_permsInBallAux_iff :
    ∀ (k idx rem : ℕ) (avail l : List ℕ), avail.Nodup →
      (l ∈ permsInBallAux k idx rem avail ↔
        l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ avail) ∧ listQuadCost idx l ≤ rem) := by
  intro k
  induction k with
  | zero =>
    intro idx rem avail l _
    constructor
    · intro h
      simp only [permsInBallAux, List.mem_singleton] at h
      subst h; simp [listQuadCost]
    · rintro ⟨hlen, -, -, -⟩
      have : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst this; simp [permsInBallAux]
  | succ k ih =>
    intro idx rem avail l hnd
    constructor
    · intro h
      simp only [permsInBallAux, List.mem_flatMap] at h
      rcases h with ⟨v, hv, hl⟩
      by_cases hc : natDist v idx * natDist v idx ≤ rem
      · simp only [hc, ↓reduceIte, List.mem_map] at hl
        rcases hl with ⟨rest, hrest, rfl⟩
        have hnd' : (avail.erase v).Nodup := hnd.erase v
        obtain ⟨h1, h2, h3, h4⟩ := (ih (idx + 1) (rem - natDist v idx * natDist v idx)
          (avail.erase v) rest hnd').mp hrest
        refine ⟨by simp [h1], ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hvr => ?_, h2⟩
          have := h3 v hvr
          exact (List.Nodup.not_mem_erase hnd) this
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv
          · exact List.mem_of_mem_erase (h3 x hx')
        · simp only [listQuadCost]; omega
      · simp [hc] at hl
    · rintro ⟨hlen, hnodup, hsub, hcost⟩
      cases l with
      | nil => simp at hlen
      | cons v rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hv_not, hrest_nodup⟩
        have hv_mem : v ∈ avail := hsub v List.mem_cons_self
        simp only [listQuadCost] at hcost
        have hcost_v : natDist v idx * natDist v idx ≤ rem := by omega
        have hrest_sub : ∀ x ∈ rest, x ∈ avail.erase v := by
          intro x hx
          have hne : x ≠ v := fun h => hv_not (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem v hx))
        have hrest_mem := (ih (idx + 1) (rem - natDist v idx * natDist v idx) (avail.erase v) rest
          (hnd.erase v)).mpr ⟨hlen, hrest_nodup, hrest_sub, by omega⟩
        simp only [permsInBallAux, List.mem_flatMap]
        refine ⟨v, hv_mem, ?_⟩
        simp only [hcost_v, ↓reduceIte, List.mem_map]
        exact ⟨rest, hrest_mem, rfl⟩

/-- Kernel-checkable chunk: all Δ-ball permutations that start with the prefix `pre`. -/
def ballChunk (m B : ℕ) (check : List ℕ → Bool) (pre : List ℕ) : Bool :=
  ((permsInBallAux (m - pre.length) pre.length (B - listQuadCost 0 pre)
      ((List.range m).filter (fun x => decide (x ∉ pre)))).map (pre ++ ·)).all check

/-- Coverage: if every admissible prefix of length `t` passes `ballChunk`, the whole ball passes. -/
theorem ballCheck_of_chunks (m B t : ℕ) (ht : t ≤ m) (check : List ℕ → Bool)
    (h : ∀ pre ∈ permsInBallAux t 0 B (List.range m), ballChunk m B check pre = true) :
    (permsInBall m B).all check = true := by
  rw [List.all_eq_true]
  intro l hl
  unfold permsInBall at hl
  obtain ⟨hlen, hnd, hsub, hcost⟩ :=
    (mem_permsInBallAux_iff m 0 B (List.range m) l (List.nodup_range)).mp hl
  set pre := l.take t with hpre
  set rest := l.drop t with hrest
  have hl_eq : l = pre ++ rest := (List.take_append_drop t l).symm
  have hpre_len : pre.length = t := by rw [hpre, List.length_take]; omega
  have hcost_split : listQuadCost 0 l = listQuadCost 0 pre + listQuadCost t rest := by
    rw [hl_eq, listQuadCost_append, hpre_len, zero_add]
  have hnd_app : (pre ++ rest).Nodup := hl_eq ▸ hnd
  have hpre_nd : pre.Nodup := (List.nodup_append.mp hnd_app).1
  have hrest_nd : rest.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj := (List.nodup_append.mp hnd_app).2.2
  have hpre_mem : pre ∈ permsInBallAux t 0 B (List.range m) := by
    refine (mem_permsInBallAux_iff t 0 B (List.range m) pre (List.nodup_range)).mpr
      ⟨hpre_len, hpre_nd, fun x hx => hsub x (List.mem_of_mem_take hx), by omega⟩
  have hch := h pre hpre_mem
  unfold ballChunk at hch
  rw [List.all_eq_true] at hch
  have hrest_mem : rest ∈ permsInBallAux (m - pre.length) pre.length (B - listQuadCost 0 pre)
      ((List.range m).filter (fun x => decide (x ∉ pre))) := by
    refine (mem_permsInBallAux_iff _ _ _ _ rest ((List.nodup_range).filter _)).mpr
      ⟨?_, hrest_nd, ?_, ?_⟩
    · rw [hrest, List.length_drop, hpre_len, hlen]
    · intro x hx
      rw [List.mem_filter]
      refine ⟨hsub x (List.mem_of_mem_drop hx), ?_⟩
      simp only [decide_eq_true_eq]
      intro hxp
      exact hdisj x hxp x hx rfl
    · rw [hpre_len]; omega
  have := hch (pre ++ rest) (List.mem_map.mpr ⟨rest, hrest_mem, rfl⟩)
  rw [hl_eq]; exact this

/-- Splitting a Boolean `List.all` into consecutive blocks of size `s`. -/
theorem all_of_chunks {α : Type*} (L : List α) (p : α → Bool) (s K : ℕ)
    (hK : L.length ≤ K * s)
    (h : ∀ k < K, ((L.drop (k * s)).take s).all p = true) : L.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hK; omega
    · exact h0
  have hk : i / s < K := by
    rw [Nat.div_lt_iff_lt_mul hs]; omega
  have hblock := h (i / s) hk
  rw [List.all_eq_true] at hblock
  apply hblock
  have hmod : i % s < s := Nat.mod_lt i hs
  have hidx : i / s * s + i % s = i := by rw [mul_comm]; exact Nat.div_add_mod i s
  have hlen1 : i % s < ((L.drop (i / s * s)).take s).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hget : ((L.drop (i / s * s)).take s)[i % s] = L[i] := by
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
  rw [← hget]
  exact List.getElem_mem hlen1

/-- `T₀` permanent via the fast Ryser evaluator (public copy). -/
lemma T0Nat_perm_eq_ryser' (m : ℕ) :
    ((T0Nat (m + 1)).permanent : ℤ) = ryserToeplitzFast (m + 1) (List.range m) := by
  have hid_eq : List.range m = List.ofFn (fun d : Fin m => ((1 : Equiv.Perm (Fin m)) d).1) := by
    apply List.ext_getElem <;> simp
  rw [hid_eq, ryserToeplitzFast_eq_permanent (1 : Equiv.Perm (Fin m))]

end ToeplitzPerm
