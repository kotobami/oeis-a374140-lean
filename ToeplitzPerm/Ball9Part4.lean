import ToeplitzPerm.SmallCasesExt

/-! In-kernel Ryser checks for `n = 9`: blocks 36–44 of the Δ-ball `2Δ ≤ 37`
(block size 60; 3047 permutations in total). Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_36 : (((permsInBall 8 37).drop (36 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_37 : (((permsInBall 8 37).drop (37 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_38 : (((permsInBall 8 37).drop (38 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_39 : (((permsInBall 8 37).drop (39 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_40 : (((permsInBall 8 37).drop (40 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_41 : (((permsInBall 8 37).drop (41 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_42 : (((permsInBall 8 37).drop (42 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_43 : (((permsInBall 8 37).drop (43 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball9_block_44 : (((permsInBall 8 37).drop (44 * 60)).take 60).all
    (ryser9LeCheck 6490667261) = true := by decide +kernel

end ToeplitzPerm
