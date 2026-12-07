import ToeplitzPerm.SmallCasesExt

/-! In-kernel Ryser checks for `n = 9`: blocks 0–8 of the Δ-ball `2Δ ≤ 37`
(block size 60; 3047 permutations in total). Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_0 : (((permsInBall 8 37).drop (0 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_1 : (((permsInBall 8 37).drop (1 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_2 : (((permsInBall 8 37).drop (2 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_3 : (((permsInBall 8 37).drop (3 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_4 : (((permsInBall 8 37).drop (4 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_5 : (((permsInBall 8 37).drop (5 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_6 : (((permsInBall 8 37).drop (6 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_7 : (((permsInBall 8 37).drop (7 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_8 : (((permsInBall 8 37).drop (8 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

end ToeplitzPerm
