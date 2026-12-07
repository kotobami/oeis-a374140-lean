import ToeplitzPerm.SmallCasesExt

/-! In-kernel Ryser checks for `n = 9`: blocks 27–35 of the Δ-ball `2Δ ≤ 37`
(block size 60; 3047 permutations in total). Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_27 : (((permsInBall 8 37).drop (27 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_28 : (((permsInBall 8 37).drop (28 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_29 : (((permsInBall 8 37).drop (29 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_30 : (((permsInBall 8 37).drop (30 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_31 : (((permsInBall 8 37).drop (31 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_32 : (((permsInBall 8 37).drop (32 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_33 : (((permsInBall 8 37).drop (33 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_34 : (((permsInBall 8 37).drop (34 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_35 : (((permsInBall 8 37).drop (35 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

end ToeplitzPerm
