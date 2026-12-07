# Run from the project root:  python3 scripts/gen/gen_small.py
# Regenerates ToeplitzPerm/Ball{9,10}Part*.lean and ToeplitzPerm/SmallCases{9,10}.lean.
# Generate balanced chunk files and the assembly file for n = 9, 10.
import math, sys, itertools
from fractions import Fraction as F

def ball_size(m, B):
    cnt = 0
    def rec(i, c, used):
        nonlocal cnt
        if i == m: cnt += 1; return
        for v in range(m):
            if not (used >> v) & 1:
                cc = c + (v - i) ** 2
                if cc <= B: rec(i + 1, cc, used | (1 << v))
    rec(0, 0, 0)
    return cnt

CFG = {
    9: dict(B=37, p0=6490667261, dq=[135749, 170501, 212241, 251260, 268192, 251260, 212241, 170501, 135749], s=60, files=6),
    10: dict(B=49, p0=514651043730, dq=[120655, 148322, 181864, 216456, 240198, 240198, 216456, 181864, 148322, 120655], s=30, files=24),
}

def gen_chunks(n):
    c = CFG[n]; m = n - 1; B = c['B']; s = c['s']
    size = ball_size(m, B)
    K = (size + s - 1) // s
    per = (K + c['files'] - 1) // c['files']
    mods = []
    for fi in range(c['files']):
        ks = list(range(fi * per, min(K, (fi + 1) * per)))
        if not ks: continue
        mod = f"Ball{n}Part{fi}"
        L = ["import ToeplitzPerm.SmallCasesExt", "",
             f"/-! In-kernel Ryser checks for `n = {n}`: blocks {ks[0]}–{ks[-1]} of the Δ-ball `2Δ ≤ {B}`",
             f"(block size {s}; {size} permutations in total). Zero `native_decide`. -/", "",
             "namespace ToeplitzPerm", ""]
        for k in ks:
            L += ["set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
                  f"theorem ball{n}_block_{k} : (((permsInBall {m} {B}).drop ({k} * {s})).take {s}).all",
                  f"    (ryser{n}LeCheck {c['p0']}) = true := by decide +kernel", ""]
        L.append("end ToeplitzPerm")
        open(f"ToeplitzPerm/{mod}.lean", "w").write("\n".join(L) + "\n")
        mods.append(mod)
    return size, K, mods

def gen_assembly(info):
  for n in info:
    L = ["import ToeplitzPerm.SmallCasesExt"]
    for mod in info[n][2]: L.append(f"import ToeplitzPerm.{mod}")
    L += ["", "/-!",
          f"# In-Kernel Verification of OEIS A374140 for `n = {n}`",
          "",
          "Same method as `SmallCases.lean` (analytic Δ-ball elimination via Theorem A(2) + Gurvits,",
          "then exact in-kernel Ryser permanents for every permutation inside the ball), with",
          "`n`-specialized allocation-free Ryser evaluators and balanced block splitting.",
          "Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only.",
          "-/", "", "open Finset BigOperators Matrix", "", "namespace ToeplitzPerm", ""]
    if True:
        c = CFG[n]; m = n - 1; B = c['B']; s = c['s']; size, K, mods = info[n]
        zeros = " ".join(["0"] * n)
        L += ["set_option maxRecDepth 200000 in",
              f"/-- Exact permanent of `T₀` for `n = {n}`: `{c['p0']}`. -/",
              f"theorem T0Nat_perm_{n} : (T0Nat {n}).permanent = {c['p0']} := by",
              f"  have h := T0Nat_perm_eq_ryser' {m}",
              f"  rw [ryserToeplitzFast_{n}_eq_col{n}Nat] at h",
              f"  have hr : ((ryserCol{n}Nat true (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ) -",
              f"      (ryserCol{n}Nat false (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ)) = {c['p0']} := by",
              "    decide +kernel",
              "  exact Int.ofNat.inj (h.trans hr)", ""]
        L += [f"set_option maxRecDepth 200000 in",
              f"theorem ball{n}_all : (permsInBall {m} {B}).all (ryser{n}LeCheck {c['p0']}) = true := by",
              f"  apply all_of_chunks _ _ {s} {K} (by decide +kernel)",
              "  intro k hk",
              "  interval_cases k"]
        for k in range(K): L.append(f"  · exact ball{n}_block_{k}")
        L.append("")
        dq = ", ".join(f"{x}/1000000" for x in c['dq'])
        L += [f"set_option maxHeartbeats 4000000 in",
              f"/-- **In-kernel proof of `OEIS_A374140_At {n}`** (zero `native_decide`, zero `sorry`). -/",
              f"theorem oeis_a374140_at_{n} : OEIS_A374140_At {n} := by",
              f"  let dq : Fin {n} → ℝ := ![{dq}]",
              f"  refine oeis_at_of_ballCheck_gen (m := {m}) (by omega) {B} dq ?_ ?_ ?_ ?_ ?_ (ryser{n}LeCheck {c['p0']})",
              f"    (fun l hl => by rw [T0Nat_perm_{n}]; exact ryser{n}LeCheck_sound {c['p0']} l hl) ball{n}_all",
              "  · intro i; fin_cases i <;> norm_num [dq]",
              "  · intro i; fin_cases i <;> norm_num [dq]",
              "  · intro i; fin_cases i <;> norm_num [dq]",
              "  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,",
              "      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]",
              "    norm_num",
              f"  · rw [show (T0Nat ({m} + 1)).permanent = {c['p0']} from T0Nat_perm_{n}]",
              "    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,",
              "      dq, T0_apply, natDist, Nat.factorial,",
              "      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]",
              "    norm_num", ""]
    L.append("end ToeplitzPerm")
    open(f"ToeplitzPerm/SmallCases{n}.lean", "w").write("\n".join(L) + "\n")
  L = ["import ToeplitzPerm.SmallCases9", "import ToeplitzPerm.SmallCases10", "", "namespace ToeplitzPerm", ""]
  if True:
    L += ["/-- **Small sizes up to 10**: OEIS A374140 holds for all `1 ≤ n ≤ 10` (kernel-verified). -/",
          "theorem oeis_a374140_small_n_le_10 : ∀ n : ℕ, 1 ≤ n → n ≤ 10 → OEIS_A374140_At n := by",
          "  intro n h1 h10",
          "  rcases Nat.lt_or_ge n 9 with h | h",
          "  · exact oeis_a374140_small_n n h1 (by omega)",
          "  · interval_cases n",
          "    · exact oeis_a374140_at_9",
          "    · exact oeis_a374140_at_10", "",
          "end ToeplitzPerm"]
    # ToeplitzPerm/SmallCasesUpTo10.lean is maintained by hand (it also states the combined proven range).
    pass

if __name__ == "__main__":
    info = {}
    for n in [9]:  # n = 10 uses gen_ball_data.py
        info[n] = gen_chunks(n)
        print(n, "ball size", info[n][0], "blocks", info[n][1], "files", info[n][2])
    gen_assembly(info)
