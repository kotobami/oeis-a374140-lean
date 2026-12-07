# Run from the project root:  python3 scripts/gen/gen_infra.py
# Generates ToeplitzPerm/SmallCasesExt.lean : Col9/Col10 Ryser checkers with soundness, chunk machinery.
def colN(N):
    r = [f"r{i}" for i in range(N)]
    rs = " ".join(r)
    prodr = " * ".join(r)
    prodrc = " * ".join(f"(r{i} + c.c{i})" for i in range(N))
    nat_args = " → ".join(["ℕ"] * N)
    s = []
    s.append(f"/-- Zero-list-allocation {N}-entry column for `n = {N}` in-kernel Ryser verification. -/")
    s.append(f"structure Col{N} where")
    for i in range(N): s.append(f"  c{i} : ℕ")
    s.append("")
    s.append(f"def mkCol{N} (w : List ℕ) (j : ℕ) : Col{N} :=")
    s.append("  ⟨" + ", ".join(f"toeplitzEntryList w {i} j" for i in range(N)) + "⟩")
    s.append("")
    s.append(f"def mkCols{N} (w : List ℕ) : ℕ → List Col{N}")
    s.append("  | 0 => []")
    s.append(f"  | j + 1 => mkCol{N} w j :: mkCols{N} w j")
    s.append("")
    s.append(f"/-- Explicit columns `{N-1}, …, 0` of the `{N} × {N}` Toeplitz matrix (shared entries). -/")
    s.append(f"def ryser{N}ColsFast (w : List ℕ) : List Col{N} :=")
    for k in range(1, N): s.append(f"  let d{k} := w.getD {k-1} 0 + 1")
    cols = []
    for j in range(N - 1, -1, -1):
        ent = []
        for i in range(N):
            dd = abs(i - j)
            ent.append("1" if dd == 0 else f"d{dd}")
        cols.append("⟨" + ", ".join(ent) + "⟩")
    s.append("  [ " + ",\n    ".join(cols) + " ]")
    s.append("")
    s.append(f"/-- Zero-allocation single-`ℕ` Ryser traversal specialized to `n = {N}`. -/")
    s.append(f"def ryserCol{N}Nat (wantPos : Bool) : List Col{N} → Bool → {nat_args} → ℕ")
    s.append(f"  | [], signPos, {', '.join(r)} =>")
    s.append(f"    if signPos == wantPos then {prodr} else 0")
    s.append(f"  | [c], signPos, {', '.join(r)} =>")
    s.append(f"    if signPos == wantPos then")
    s.append(f"      {prodrc}")
    s.append(f"    else {prodr}")
    s.append(f"  | c :: cs, signPos, {', '.join(r)} =>")
    s.append(f"    ryserCol{N}Nat wantPos cs (!signPos) {rs} +")
    s.append(f"    ryserCol{N}Nat wantPos cs signPos")
    s.append("      " + " ".join(f"(r{i} + c.c{i})" for i in range(N)))
    s.append("")
    zeros = " ".join(["0"] * N)
    s.append(f"def ryser{N}LeCheck (p0 : ℕ) (w : List ℕ) : Bool :=")
    s.append(f"  let cols := ryser{N}ColsFast w")
    s.append(f"  decide (p0 + ryserCol{N}Nat false cols true {zeros} ≤")
    s.append(f"    ryserCol{N}Nat true cols true {zeros})")
    s.append("")
    s.append(f"lemma ryser{N}ColsFast_eq_mkCols{N} (w : List ℕ) :")
    s.append(f"    ryser{N}ColsFast w = mkCols{N} w {N} := rfl")
    s.append("")
    s.append(f"lemma listProdNat_{N} ({rs} : ℕ) :")
    s.append(f"    listProdNat [{', '.join(r)}] = {prodr} := by")
    s.append("  simp only [listProdNat, mul_one]; ring")
    s.append("")
    s.append(f"lemma ryserCol{N}Nat_eq_ryserTreeNat (w : List ℕ) :")
    s.append(f"    ∀ (j : ℕ) (signPos : Bool) ({rs} : ℕ),")
    s.append(f"      ryserCol{N}Nat true (mkCols{N} w j) signPos {rs} =")
    s.append(f"        (ryserTreeNat w j signPos [{', '.join(r)}]).1 ∧")
    s.append(f"      ryserCol{N}Nat false (mkCols{N} w j) signPos {rs} =")
    s.append(f"        (ryserTreeNat w j signPos [{', '.join(r)}]).2 := by")
    s.append("  intro j")
    s.append("  induction j with")
    s.append("  | zero =>")
    s.append(f"    intro signPos {rs}")
    s.append(f"    cases signPos <;> simp [mkCols{N}, ryserCol{N}Nat, ryserTreeNat, listProdNat_{N}]")
    s.append("  | succ j' ih =>")
    s.append("    cases j' with")
    s.append("    | zero =>")
    s.append(f"      intro signPos {rs}")
    s.append(f"      cases signPos <;> simp [mkCols{N}, mkCol{N}, ryserCol{N}Nat, ryserTreeNat, addToeplitzCol, listProdNat_{N}]")
    s.append("    | succ j'' =>")
    s.append(f"      intro signPos {rs}")
    s.append(f"      have h0 := ih (!signPos) {rs}")
    s.append("      have h1 := ih signPos")
    s.append("        " + " ".join(f"(r{i} + (mkCol{N} w (j'' + 1)).c{i})" for i in range(N)))
    s.append(f"      have hadd : addToeplitzCol w (j'' + 1) 0 [{', '.join(r)}] =")
    s.append("          [" + ", ".join(f"r{i} + (mkCol{N} w (j'' + 1)).c{i}" for i in range(N)) + "] := rfl")
    s.append(f"      simp only [mkCols{N}, ryserCol{N}Nat, ryserTreeNat, hadd]")
    s.append(f"      simp only [mkCols{N}, ryserTreeNat] at h0 h1")
    s.append("      exact ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2]⟩")
    s.append("")
    s.append(f"lemma ryserToeplitzFast_{N}_eq_col{N}Nat (w : List ℕ) :")
    s.append(f"    ryserToeplitzFast {N} w =")
    s.append(f"      (ryserCol{N}Nat true (ryser{N}ColsFast w) true {zeros} : ℤ) -")
    s.append(f"      (ryserCol{N}Nat false (ryser{N}ColsFast w) true {zeros} : ℤ) := by")
    s.append("  unfold ryserToeplitzFast")
    s.append(f"  rw [ryser{N}ColsFast_eq_mkCols{N}]")
    s.append(f"  have h := ryserCol{N}Nat_eq_ryserTreeNat w {N} true {zeros}")
    s.append(f"  have hrep : List.replicate {N} 0 = [{', '.join(['0'] * N)}] := rfl")
    s.append("  rw [hrep, h.1, h.2]")
    s.append("")
    s.append(f"lemma ryser{N}LeCheck_sound (p0 : ℕ) (w : List ℕ)")
    s.append(f"    (h : ryser{N}LeCheck p0 w = true) :")
    s.append(f"    (p0 : ℤ) ≤ ryserToeplitzFast {N} w := by")
    s.append(f"  rw [ryserToeplitzFast_{N}_eq_col{N}Nat]")
    s.append(f"  unfold ryser{N}LeCheck at h")
    s.append("  have hnat := of_decide_eq_true h")
    s.append("  omega")
    s.append("")
    return "\n".join(s)

header = '''import ToeplitzPerm.SmallCases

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

'''

chunk = r'''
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
'''

with open("ToeplitzPerm/SmallCasesExt.lean", "w") as f:
    f.write(header + colN(9) + "\n" + colN(10) + chunk)
print("written")
