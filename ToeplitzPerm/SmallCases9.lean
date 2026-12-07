import ToeplitzPerm.SmallCasesExt
import ToeplitzPerm.Ball9Part0
import ToeplitzPerm.Ball9Part1
import ToeplitzPerm.Ball9Part2
import ToeplitzPerm.Ball9Part3
import ToeplitzPerm.Ball9Part4
import ToeplitzPerm.Ball9Part5

/-!
# In-Kernel Verification of OEIS A374140 for `n = 9`

Same method as `SmallCases.lean` (analytic Δ-ball elimination via Theorem A(2) + Gurvits,
then exact in-kernel Ryser permanents for every permutation inside the ball), with
`n`-specialized allocation-free Ryser evaluators and balanced block splitting.
Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
/-- Exact permanent of `T₀` for `n = 9`: `6490667261`. -/
theorem T0Nat_perm_9 : (T0Nat 9).permanent = 6490667261 := by
  have h := T0Nat_perm_eq_ryser' 8
  rw [ryserToeplitzFast_9_eq_col9Nat] at h
  have hr : ((ryserCol9Nat true (ryser9ColsFast (List.range 8)) true 0 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol9Nat false (ryser9ColsFast (List.range 8)) true 0 0 0 0 0 0 0 0 0 : ℤ)) = 6490667261 := by
    decide +kernel
  exact Int.ofNat.inj (h.trans hr)

set_option maxRecDepth 200000 in
theorem ball9_all : (permsInBall 8 37).all (ryser9LeCheck 6490667261) = true := by
  apply all_of_chunks _ _ 60 51 (by decide +kernel)
  intro k hk
  interval_cases k
  · exact ball9_block_0
  · exact ball9_block_1
  · exact ball9_block_2
  · exact ball9_block_3
  · exact ball9_block_4
  · exact ball9_block_5
  · exact ball9_block_6
  · exact ball9_block_7
  · exact ball9_block_8
  · exact ball9_block_9
  · exact ball9_block_10
  · exact ball9_block_11
  · exact ball9_block_12
  · exact ball9_block_13
  · exact ball9_block_14
  · exact ball9_block_15
  · exact ball9_block_16
  · exact ball9_block_17
  · exact ball9_block_18
  · exact ball9_block_19
  · exact ball9_block_20
  · exact ball9_block_21
  · exact ball9_block_22
  · exact ball9_block_23
  · exact ball9_block_24
  · exact ball9_block_25
  · exact ball9_block_26
  · exact ball9_block_27
  · exact ball9_block_28
  · exact ball9_block_29
  · exact ball9_block_30
  · exact ball9_block_31
  · exact ball9_block_32
  · exact ball9_block_33
  · exact ball9_block_34
  · exact ball9_block_35
  · exact ball9_block_36
  · exact ball9_block_37
  · exact ball9_block_38
  · exact ball9_block_39
  · exact ball9_block_40
  · exact ball9_block_41
  · exact ball9_block_42
  · exact ball9_block_43
  · exact ball9_block_44
  · exact ball9_block_45
  · exact ball9_block_46
  · exact ball9_block_47
  · exact ball9_block_48
  · exact ball9_block_49
  · exact ball9_block_50

set_option maxHeartbeats 4000000 in
/-- **In-kernel proof of `OEIS_A374140_At 9`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_9 : OEIS_A374140_At 9 := by
  let dq : Fin 9 → ℝ := ![135749/1000000, 170501/1000000, 212241/1000000, 251260/1000000, 268192/1000000, 251260/1000000, 212241/1000000, 170501/1000000, 135749/1000000]
  refine oeis_at_of_ballCheck_gen (m := 8) (by omega) 37 dq ?_ ?_ ?_ ?_ ?_ (ryser9LeCheck 6490667261)
    (fun l hl => by rw [T0Nat_perm_9]; exact ryser9LeCheck_sound 6490667261 l hl) ball9_all
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (8 + 1)).permanent = 6490667261 from T0Nat_perm_9]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

end ToeplitzPerm
