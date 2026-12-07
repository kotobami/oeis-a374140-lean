# Run from the project root:  python3 scripts/gen/gen_n11.py
# Generates the n = 11 in-kernel verification (prefix-chunked Δ-ball, no literal data):
#   ToeplitzPerm/SmallCasesExt11.lean  (11-column Ryser evaluator + soundness)
#   ToeplitzPerm/Ball11Part{f}.lean    (one `ballChunk` lemma per length-4 prefix, round-robin over files)
#   ToeplitzPerm/SmallCases11.lean     (assembly: T0Nat_perm_11, ball11_all, oeis_a374140_at_11)
import glob, os, re
src = open("scripts/gen/gen_infra.py").read()
fn = src[src.index("def colN(N):"):src.index("header = '''")]
exec(fn)  # defines colN
n, m, B, t, F = 11, 10, 62, 4, 24
p0 = 49787897503031
dq = [108565, 131058, 158323, 187927, 212884, 222989, 212884, 187927, 158323, 131058, 108565]
# prefixes in the exact order of `permsInBallAux t 0 B (List.range m)`
def prefixes():
    out = []
    def rec(p, c, avail):
        i = len(p)
        if i == t: out.append(list(p)); return
        for v in avail:
            cc = c + (v - i) ** 2
            if cc <= B:
                rest = list(avail); rest.remove(v); rec(p + [v], cc, rest)
    rec([], 0, list(range(m)))
    return out

SUB = 8   # at most SUB permutations per theorem (kernel memory grows ~0.1 GB per 11x11 Ryser check)
pres = prefixes()
K = len(pres)
# completions per prefix, in the order produced by permsInBallAux
def completions(pre):
    out = []
    c0 = sum((v - i) ** 2 for i, v in enumerate(pre))
    avail = [x for x in range(m) if x not in pre]
    def rec(p, c, av):
        i = len(p)
        if i == m: out.append(p); return
        for v in av:
            cc = c + (v - i) ** 2
            if cc <= B:
                r = list(av); r.remove(v); rec(p + [v], cc, r)
    rec(list(pre), c0, avail)
    return out
cnt = [len(completions(x)) for x in pres]
ext = ["import ToeplitzPerm.SmallCasesExt", "",
       "/-!", "# 11-Column Ryser Evaluator for In-Kernel Verification at `n = 11`", "",
       "Same construction as `SmallCasesExt.lean` for `n = 9, 10`, plus `chunkList`, the explicit",
       "list behind `ballChunk`, so that a large prefix chunk can be split into small kernel checks.",
       "No `sorry`, no `native_decide`, no new axioms.", "-/", "",
       "open Finset BigOperators Matrix", "", "namespace ToeplitzPerm", "",
       "/-- The permutations checked by `ballChunk m B check pre`. -/",
       "def chunkList (m B : ℕ) (pre : List ℕ) : List (List ℕ) :=",
       "  (permsInBallAux (m - pre.length) pre.length (B - listQuadCost 0 pre)",
       "    ((List.range m).filter (fun x => decide (x ∉ pre)))).map (pre ++ ·)", "",
       "lemma ballChunk_eq_all_chunkList (m B : ℕ) (check : List ℕ → Bool) (pre : List ℕ) :",
       "    ballChunk m B check pre = (chunkList m B pre).all check := rfl", ""]
open("ToeplitzPerm/SmallCasesExt11.lean", "w").write("\n".join(ext) + "\n" + colN(n) + "\nend ToeplitzPerm\n")
for f in glob.glob("ToeplitzPerm/Ball11Part*.lean"): os.remove(f)
chk = f"ryser{n}LeCheck {p0}"
# greedy balance of prefixes over F files by permutation count
load = [0] * F; owner = [0] * K
for k in sorted(range(K), key=lambda k: -cnt[k]):
    f = min(range(F), key=lambda f: load[f]); owner[k] = f; load[f] += max(cnt[k], 1)
mods = []
def lit(l): return "[" + ", ".join(map(str, l)) + "]"
for fi in range(F):
    L = ["import ToeplitzPerm.SmallCasesExt11", "",
         f"/-! In-kernel Ryser checks for `n = {n}` (Δ-ball `2Δ ≤ {B}`, length-{t} prefixes, file {fi} of {F}).",
         f"Chunks with more than {SUB} permutations are split into sub-blocks. Zero `native_decide`. -/", "",
         "namespace ToeplitzPerm", ""]
    for k in [k for k in range(K) if owner[k] == fi]:
        L += ["set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in"]
        if cnt[k] <= SUB:
            L += [f"theorem ball{n}_pre_{k} : (((permsInBallAux {t} 0 {B} (List.range {m})).drop {k}).take 1).all",
                  f"    (ballChunk {m} {B} ({chk})) = true := by decide +kernel", ""]
        else:
            J = (cnt[k] + SUB - 1) // SUB
            pre = lit(pres[k])
            for j in range(J):
                L += [f"theorem ball{n}_pre_{k}_{j} : (((chunkList {m} {B} {pre}).drop ({j} * {SUB})).take {SUB}).all",
                      f"    ({chk}) = true := by decide +kernel", "",
                      "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in"]
            L += [f"theorem ball{n}_pre_{k} : (((permsInBallAux {t} 0 {B} (List.range {m})).drop {k}).take 1).all",
                  f"    (ballChunk {m} {B} ({chk})) = true := by",
                  f"  have hpre : ((permsInBallAux {t} 0 {B} (List.range {m})).drop {k}).take 1 = [{pre}] := by",
                  "    decide +kernel",
                  "  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]",
                  f"  exact all_of_chunks _ _ {SUB} {J} (by decide +kernel) (fun j hj => by",
                  "    interval_cases j"]
            L += [f"    · exact ball{n}_pre_{k}_{j}" for j in range(J)]
            L += ["  )", ""]
    L.append("end ToeplitzPerm")
    mod = f"Ball{n}Part{fi}"
    open(f"ToeplitzPerm/{mod}.lean", "w").write("\n".join(L) + "\n")
    mods.append(mod)
print("K", K, "perms", sum(cnt), "theorems", sum(1 if c <= SUB else (c + SUB - 1) // SUB + 1 for c in cnt), "file loads", min(load), max(load))
zeros = " ".join(["0"] * n)
dqs = ", ".join(f"{x}/1000000" for x in dq)
S = ["import ToeplitzPerm.SmallCasesExt11"] + [f"import ToeplitzPerm.{x}" for x in mods]
S += ["", "/-!", f"# In-Kernel Verification of OEIS A374140 for `n = {n}`", "",
      "Analytic Δ-ball elimination (Theorem A(2) + Gurvits) outside `2Δ ≤ 62`, then exact in-kernel",
      f"Ryser permanents for all 109,437 permutations inside, split into {K:,} length-4 prefix chunks",
      "(`ballCheck_of_chunks`, `all_of_chunks` from `SmallCasesExt.lean`). Chunks with more than 8",
      "completions are split further into sub-blocks of 8 (`chunkList`, `SmallCasesExt11.lean`).",
      "Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only.", "-/", "",
      "open Finset BigOperators Matrix", "", "namespace ToeplitzPerm", "",
      "set_option maxRecDepth 200000 in",
      f"/-- Exact permanent of `T₀` for `n = {n}`: `{p0}`. -/",
      f"theorem T0Nat_perm_{n} : (T0Nat {n}).permanent = {p0} := by",
      f"  have h := T0Nat_perm_eq_ryser' {m}",
      f"  rw [ryserToeplitzFast_{n}_eq_col{n}Nat] at h",
      f"  have hr : ((ryserCol{n}Nat true (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ) -",
      f"      (ryserCol{n}Nat false (ryser{n}ColsFast (List.range {m})) true {zeros} : ℤ)) = {p0} := by",
      "    decide +kernel", "  exact Int.ofNat.inj (h.trans hr)", "",
      "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
      f"theorem ball{n}_all : (permsInBall {m} {B}).all ({chk}) = true := by",
      f"  apply ballCheck_of_chunks {m} {B} {t} (by norm_num)",
      f"  have h := all_of_chunks (permsInBallAux {t} 0 {B} (List.range {m})) (ballChunk {m} {B} ({chk})) 1 {K}",
      "    (by decide +kernel) (fun k hk => by", "      interval_cases k"]
for k in range(K):
    S.append(f"      · exact ball{n}_pre_{k}")
S += ["    )", "  exact List.all_eq_true.mp h", "",
      "set_option maxHeartbeats 4000000 in",
      f"/-- **In-kernel proof of `OEIS_A374140_At {n}`** (zero `native_decide`, zero `sorry`). -/",
      f"theorem oeis_a374140_at_{n} : OEIS_A374140_At {n} := by",
      f"  let dq : Fin {n} → ℝ := ![{dqs}]",
      f"  refine oeis_at_of_ballCheck_gen (m := {m}) (by omega) {B} dq ?_ ?_ ?_ ?_ ?_ ({chk})",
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
print("prefixes K =", K, "files", len(mods))
