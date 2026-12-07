import ToeplitzPerm.SmallCasesExt

/-!
# 11-Column Ryser Evaluator for In-Kernel Verification at `n = 11`

Same construction as `SmallCasesExt.lean` for `n = 9, 10`, plus `chunkList`, the explicit
list behind `ballChunk`, so that a large prefix chunk can be split into small kernel checks.
No `sorry`, no `native_decide`, no new axioms.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

/-- The permutations checked by `ballChunk m B check pre`. -/
def chunkList (m B : ℕ) (pre : List ℕ) : List (List ℕ) :=
  (permsInBallAux (m - pre.length) pre.length (B - listQuadCost 0 pre)
    ((List.range m).filter (fun x => decide (x ∉ pre)))).map (pre ++ ·)

lemma ballChunk_eq_all_chunkList (m B : ℕ) (check : List ℕ → Bool) (pre : List ℕ) :
    ballChunk m B check pre = (chunkList m B pre).all check := rfl

/-- Zero-list-allocation 11-entry column for `n = 11` in-kernel Ryser verification. -/
structure Col11 where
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
  c10 : ℕ

def mkCol11 (w : List ℕ) (j : ℕ) : Col11 :=
  ⟨toeplitzEntryList w 0 j, toeplitzEntryList w 1 j, toeplitzEntryList w 2 j, toeplitzEntryList w 3 j, toeplitzEntryList w 4 j, toeplitzEntryList w 5 j, toeplitzEntryList w 6 j, toeplitzEntryList w 7 j, toeplitzEntryList w 8 j, toeplitzEntryList w 9 j, toeplitzEntryList w 10 j⟩

def mkCols11 (w : List ℕ) : ℕ → List Col11
  | 0 => []
  | j + 1 => mkCol11 w j :: mkCols11 w j

/-- Explicit columns `10, …, 0` of the `11 × 11` Toeplitz matrix (shared entries). -/
def ryser11ColsFast (w : List ℕ) : List Col11 :=
  let d1 := w.getD 0 0 + 1
  let d2 := w.getD 1 0 + 1
  let d3 := w.getD 2 0 + 1
  let d4 := w.getD 3 0 + 1
  let d5 := w.getD 4 0 + 1
  let d6 := w.getD 5 0 + 1
  let d7 := w.getD 6 0 + 1
  let d8 := w.getD 7 0 + 1
  let d9 := w.getD 8 0 + 1
  let d10 := w.getD 9 0 + 1
  [ ⟨d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, 1⟩,
    ⟨d9, d8, d7, d6, d5, d4, d3, d2, d1, 1, d1⟩,
    ⟨d8, d7, d6, d5, d4, d3, d2, d1, 1, d1, d2⟩,
    ⟨d7, d6, d5, d4, d3, d2, d1, 1, d1, d2, d3⟩,
    ⟨d6, d5, d4, d3, d2, d1, 1, d1, d2, d3, d4⟩,
    ⟨d5, d4, d3, d2, d1, 1, d1, d2, d3, d4, d5⟩,
    ⟨d4, d3, d2, d1, 1, d1, d2, d3, d4, d5, d6⟩,
    ⟨d3, d2, d1, 1, d1, d2, d3, d4, d5, d6, d7⟩,
    ⟨d2, d1, 1, d1, d2, d3, d4, d5, d6, d7, d8⟩,
    ⟨d1, 1, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩,
    ⟨1, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ ]

/-- Zero-allocation single-`ℕ` Ryser traversal specialized to `n = 11`. -/
def ryserCol11Nat (wantPos : Bool) : List Col11 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10 =>
    if signPos == wantPos then r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 * r10 else 0
  | [c], signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10 =>
    if signPos == wantPos then
      (r0 + c.c0) * (r1 + c.c1) * (r2 + c.c2) * (r3 + c.c3) * (r4 + c.c4) * (r5 + c.c5) * (r6 + c.c6) * (r7 + c.c7) * (r8 + c.c8) * (r9 + c.c9) * (r10 + c.c10)
    else r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 * r10
  | c :: cs, signPos, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10 =>
    ryserCol11Nat wantPos cs (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 +
    ryserCol11Nat wantPos cs signPos
      (r0 + c.c0) (r1 + c.c1) (r2 + c.c2) (r3 + c.c3) (r4 + c.c4) (r5 + c.c5) (r6 + c.c6) (r7 + c.c7) (r8 + c.c8) (r9 + c.c9) (r10 + c.c10)

def ryser11LeCheck (p0 : ℕ) (w : List ℕ) : Bool :=
  let cols := ryser11ColsFast w
  decide (p0 + ryserCol11Nat false cols true 0 0 0 0 0 0 0 0 0 0 0 ≤
    ryserCol11Nat true cols true 0 0 0 0 0 0 0 0 0 0 0)

lemma ryser11ColsFast_eq_mkCols11 (w : List ℕ) :
    ryser11ColsFast w = mkCols11 w 11 := rfl

lemma listProdNat_11 (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : ℕ) :
    listProdNat [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] = r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 * r10 := by
  simp only [listProdNat, mul_one]; ring

lemma ryserCol11Nat_eq_ryserTreeNat (w : List ℕ) :
    ∀ (j : ℕ) (signPos : Bool) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : ℕ),
      ryserCol11Nat true (mkCols11 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]).1 ∧
      ryserCol11Nat false (mkCols11 w j) signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 =
        (ryserTreeNat w j signPos [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]).2 := by
  intro j
  induction j with
  | zero =>
    intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
    cases signPos <;> simp [mkCols11, ryserCol11Nat, ryserTreeNat, listProdNat_11]
  | succ j' ih =>
    cases j' with
    | zero =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      cases signPos <;> simp [mkCols11, mkCol11, ryserCol11Nat, ryserTreeNat, addToeplitzCol, listProdNat_11]
    | succ j'' =>
      intro signPos r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      have h0 := ih (!signPos) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      have h1 := ih signPos
        (r0 + (mkCol11 w (j'' + 1)).c0) (r1 + (mkCol11 w (j'' + 1)).c1) (r2 + (mkCol11 w (j'' + 1)).c2) (r3 + (mkCol11 w (j'' + 1)).c3) (r4 + (mkCol11 w (j'' + 1)).c4) (r5 + (mkCol11 w (j'' + 1)).c5) (r6 + (mkCol11 w (j'' + 1)).c6) (r7 + (mkCol11 w (j'' + 1)).c7) (r8 + (mkCol11 w (j'' + 1)).c8) (r9 + (mkCol11 w (j'' + 1)).c9) (r10 + (mkCol11 w (j'' + 1)).c10)
      have hadd : addToeplitzCol w (j'' + 1) 0 [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] =
          [r0 + (mkCol11 w (j'' + 1)).c0, r1 + (mkCol11 w (j'' + 1)).c1, r2 + (mkCol11 w (j'' + 1)).c2, r3 + (mkCol11 w (j'' + 1)).c3, r4 + (mkCol11 w (j'' + 1)).c4, r5 + (mkCol11 w (j'' + 1)).c5, r6 + (mkCol11 w (j'' + 1)).c6, r7 + (mkCol11 w (j'' + 1)).c7, r8 + (mkCol11 w (j'' + 1)).c8, r9 + (mkCol11 w (j'' + 1)).c9, r10 + (mkCol11 w (j'' + 1)).c10] := rfl
      simp only [mkCols11, ryserCol11Nat, ryserTreeNat, hadd]
      simp only [mkCols11, ryserTreeNat] at h0 h1
      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩

lemma ryserToeplitzFast_11_eq_col11Nat (w : List ℕ) :
    ryserToeplitzFast 11 w =
      (ryserCol11Nat true (ryser11ColsFast w) true 0 0 0 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol11Nat false (ryser11ColsFast w) true 0 0 0 0 0 0 0 0 0 0 0 : ℤ) := by
  unfold ryserToeplitzFast
  rw [ryser11ColsFast_eq_mkCols11]
  have h := ryserCol11Nat_eq_ryserTreeNat w 11 true 0 0 0 0 0 0 0 0 0 0 0
  have hrep : List.replicate 11 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hrep, h.1, h.2]

lemma ryser11LeCheck_sound (p0 : ℕ) (w : List ℕ)
    (h : ryser11LeCheck p0 w = true) :
    (p0 : ℤ) ≤ ryserToeplitzFast 11 w := by
  rw [ryserToeplitzFast_11_eq_col11Nat]
  unfold ryser11LeCheck at h
  have hnat := of_decide_eq_true h
  omega

end ToeplitzPerm
