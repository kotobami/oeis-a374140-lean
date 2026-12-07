# Run from the project root:  python3 scripts/gen/gen_ball_data.py 10
# Generates ToeplitzPerm/Ball{n}Data.lean (the Δ-ball as explicit literal blocks + one kernel-checked
# equality with `permsInBall`), ToeplitzPerm/Ball{n}Part*.lean (Ryser checks on literal blocks) and
# ToeplitzPerm/SmallCases{n}.lean.  Avoids re-generating the ball inside every block lemma.
import sys, math, glob, os
CFG = {
    9: dict(B=37, p0=6490667261, dq=[135749, 170501, 212241, 251260, 268192, 251260, 212241, 170501, 135749], s=30, files=6),
    10: dict(B=49, p0=514651043730, dq=[120655, 148322, 181864, 216456, 240198, 240198, 216456, 181864, 148322, 120655], s=30, files=16),
}
def ball(m, B):
    out = []
    def rec(p, c, avail):
        i = len(p)
        if i == m: out.append(list(p)); return
        for v in avail:  # same order as permsInBallAux (avail kept in increasing order, erase preserves order)
            cc = c + (v - i) ** 2
            if cc <= B:
                rest = list(avail); rest.remove(v)
                rec(p + [v], cc, rest)
    rec([], 0, list(range(m)))
    return out
def lit(l): return "[" + ",".join(str(x) for x in l) + "]"
def main(n):
    c = CFG[n]; m = n - 1; B = c['B']; s = c['s']; p0 = c['p0']
    perms = ball(m, B)
    blocks = [perms[i:i + s] for i in range(0, len(perms), s)]
    K = len(blocks)
    D = [f"/-! Explicit Δ-ball `2Δ ≤ {B}` for `n = {n}` ({len(perms)} permutations, {K} blocks of ≤ {s}),",
         "in exactly the order produced by `permsInBall`, plus a single kernel-checked equality. -/", "",
         "import ToeplitzPerm.SmallCasesExt", ""]
    D = ["import ToeplitzPerm.SmallCasesExt", "",
         f"/-! Explicit Δ-ball `2Δ ≤ {B}` for `n = {n}` ({len(perms)} permutations, {K} blocks of ≤ {s}),",
         "in exactly the order produced by `permsInBall`, plus one kernel-checked equality. -/", "",
         "namespace ToeplitzPerm", ""]
    for k, blk in enumerate(blocks):
        D.append(f"def ball{n}Blk{k} : List (List ℕ) := [" + ", ".join(lit(p) for p in blk) + "]")
    D.append("")
    D.append(f"/-- The Δ-ball for `n = {n}` as an explicit list of blocks. -/")
    D.append(f"def ball{n}Blocks : List (List (List ℕ)) := [" + ", ".join(f"ball{n}Blk{k}" for k in range(K)) + "]")
    D.append("")
    D += ["set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
          f"theorem permsInBall_eq_ball{n}Blocks : permsInBall {m} {B} = (ball{n}Blocks).flatten := by",
          "  decide +kernel", "", "end ToeplitzPerm"]
    open(f"ToeplitzPerm/Ball{n}Data.lean", "w").write("\n".join(D) + "\n")
    for f in glob.glob(f"ToeplitzPerm/Ball{n}Part*.lean"): os.remove(f)
    per = (K + c['files'] - 1) // c['files']
    mods = []
    for fi in range(c['files']):
        ks = list(range(fi * per, min(K, (fi + 1) * per)))
        if not ks: continue
        L = [f"import ToeplitzPerm.Ball{n}Data", "",
             f"/-! In-kernel Ryser checks for `n = {n}`, literal blocks {ks[0]}–{ks[-1]}. Zero `native_decide`. -/", "",
             "namespace ToeplitzPerm", ""]
        for k in ks:
            L += ["set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
                  f"theorem ball{n}_blk_{k} : (ball{n}Blk{k}).all (ryser{n}LeCheck {p0}) = true := by decide +kernel", ""]
        L.append("end ToeplitzPerm")
        mod = f"Ball{n}Part{fi}"
        open(f"ToeplitzPerm/{mod}.lean", "w").write("\n".join(L) + "\n")
        mods.append(mod)
    zeros = " ".join(["0"] * n)
    dq = ", ".join(f"{x}/1000000" for x in c['dq'])
    S = ["import ToeplitzPerm.SmallCasesExt", f"import ToeplitzPerm.Ball{n}Data"] + [f"import ToeplitzPerm.{x}" for x in mods]
    S += ["", "/-!", f"# In-Kernel Verification of OEIS A374140 for `n = {n}`", "",
          "Same method as `SmallCases.lean` (analytic Δ-ball elimination via Theorem A(2) + Gurvits,",
          "then exact in-kernel Ryser permanents for every permutation inside the ball), with an",
          "`n`-specialized allocation-free Ryser evaluator. The ball is given as explicit literal blocks",
          f"(`Ball{n}Data.lean`) whose concatenation is proved equal to `permsInBall` by one kernel evaluation.",
          "Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only.", "-/", "",
          "open Finset BigOperators Matrix", "", "namespace ToeplitzPerm", "",
          "set_option maxRecDepth 200000 in",
          f"/-- Exact permanent of `T₀` for `n = {n}`: `{p0}`. -/",
          f"theorem T0Nat_perm_{n} : (T0Nat {n}).permanent = {p0} := by",
          f"  have h := T0Nat_perm_eq_ryser' {m}",
          f"  rw [ryserToeplitzFast_{n}_eq_col{n}Nat] at h",
          f"  have hr : ((ryserCol{n}Nat true (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ) -",
          f"      (ryserCol{n}Nat false (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ)) = {p0} := by",
          "    decide +kernel",
          "  exact Int.ofNat.inj (h.trans hr)", "",
          "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
          f"theorem ball{n}_all : (permsInBall {m} {B}).all (ryser{n}LeCheck {p0}) = true := by",
          f"  rw [permsInBall_eq_ball{n}Blocks, List.all_eq_true]",
          "  intro l hl",
          "  obtain ⟨blk, hblk, hl⟩ := List.mem_flatten.mp hl",
          f"  have key : ∀ b ∈ ball{n}Blocks, b.all (ryser{n}LeCheck {p0}) = true := by",
          "    intro b hb",
          f"    unfold ball{n}Blocks at hb"]
    for k in range(K):
        S.append("    rcases List.mem_cons.mp hb with rfl | hb")
        S.append(f"    · exact ball{n}_blk_{k}")
    S += ["    simp at hb",
          "  exact List.all_eq_true.mp (key blk hblk) l hl", "",
          "set_option maxHeartbeats 4000000 in",
          f"/-- **In-kernel proof of `OEIS_A374140_At {n}`** (zero `native_decide`, zero `sorry`). -/",
          f"theorem oeis_a374140_at_{n} : OEIS_A374140_At {n} := by",
          f"  let dq : Fin {n} → ℝ := ![{dq}]",
          f"  refine oeis_at_of_ballCheck_gen (m := {m}) (by omega) {B} dq ?_ ?_ ?_ ?_ ?_ (ryser{n}LeCheck {p0})",
          f"    (fun l hl => by rw [T0Nat_perm_{n}]; exact ryser{n}LeCheck_sound {p0} l hl) ball{n}_all",
          "  · intro i; fin_cases i <;> norm_num [dq]",
          "  · intro i; fin_cases i <;> norm_num [dq]",
          "  · intro i; fin_cases i <;> norm_num [dq]",
          "  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,",
          "      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]",
          "    norm_num",
          f"  · rw [show (T0Nat ({m} + 1)).permanent = {p0} from T0Nat_perm_{n}]",
          "    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,",
          "      dq, T0_apply, natDist, Nat.factorial,",
          "      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]",
          "    norm_num", "", "end ToeplitzPerm"]
    open(f"ToeplitzPerm/SmallCases{n}.lean", "w").write("\n".join(S) + "\n")
    print(n, "perms", len(perms), "blocks", K, "files", mods)
if __name__ == "__main__":
    main(int(sys.argv[1]))
