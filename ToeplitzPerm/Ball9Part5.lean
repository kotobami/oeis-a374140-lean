import ToeplitzPerm.SmallCasesExt

/-! In-kernel Ryser checks for `n = 9`: blocks 45–50 of the Δ-ball `2Δ ≤ 37`
(block size 60; 3047 permutations in total). Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_45 : (((permsInBall 8 37).drop (45 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_46 : (((permsInBall 8 37).drop (46 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_47 : (((permsInBall 8 37).drop (47 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_48 : (((permsInBall 8 37).drop (48 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_49 : (((permsInBall 8 37).drop (49 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_50 : (((permsInBall 8 37).drop (50 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

end ToeplitzPerm
