import ToeplitzPerm.SmallCasesExt

/-! In-kernel Ryser checks for `n = 9`: blocks 18–26 of the Δ-ball `2Δ ≤ 37`
(block size 60; 3047 permutations in total). Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_18 : (((permsInBall 8 37).drop (18 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_19 : (((permsInBall 8 37).drop (19 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_20 : (((permsInBall 8 37).drop (20 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_21 : (((permsInBall 8 37).drop (21 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_22 : (((permsInBall 8 37).drop (22 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_23 : (((permsInBall 8 37).drop (23 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_24 : (((permsInBall 8 37).drop (24 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_25 : (((permsInBall 8 37).drop (25 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_26 : (((permsInBall 8 37).drop (26 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

end ToeplitzPerm
