import ToeplitzPerm.SmallCasesExt11

/-! In-kernel Ryser checks for `n = 11` (Δ-ball `2Δ ≤ 62`, length-4 prefixes, file 2 of 24).
Chunks with more than 8 permutations are split into sub-blocks. Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_0 : (((chunkList 10 62 [0, 1, 8, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_1 : (((chunkList 10 62 [0, 1, 8, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_2 : (((chunkList 10 62 [0, 1, 8, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_3 : (((chunkList 10 62 [0, 1, 8, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_4 : (((chunkList 10 62 [0, 1, 8, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_5 : (((chunkList 10 62 [0, 1, 8, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_6 : (((chunkList 10 62 [0, 1, 8, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_7 : (((chunkList 10 62 [0, 1, 8, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_8 : (((chunkList 10 62 [0, 1, 8, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_9 : (((chunkList 10 62 [0, 1, 8, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43_10 : (((chunkList 10 62 [0, 1, 8, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_43 : (((permsInBallAux 4 0 62 (List.range 10)).drop 43).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 43).take 1 = [[0, 1, 8, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_43_0
    · exact ball11_pre_43_1
    · exact ball11_pre_43_2
    · exact ball11_pre_43_3
    · exact ball11_pre_43_4
    · exact ball11_pre_43_5
    · exact ball11_pre_43_6
    · exact ball11_pre_43_7
    · exact ball11_pre_43_8
    · exact ball11_pre_43_9
    · exact ball11_pre_43_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_52 : (((permsInBallAux 4 0 62 (List.range 10)).drop 52).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_0 : (((chunkList 10 62 [0, 2, 1, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_1 : (((chunkList 10 62 [0, 2, 1, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_2 : (((chunkList 10 62 [0, 2, 1, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_3 : (((chunkList 10 62 [0, 2, 1, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_4 : (((chunkList 10 62 [0, 2, 1, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_5 : (((chunkList 10 62 [0, 2, 1, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_6 : (((chunkList 10 62 [0, 2, 1, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_7 : (((chunkList 10 62 [0, 2, 1, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_8 : (((chunkList 10 62 [0, 2, 1, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_9 : (((chunkList 10 62 [0, 2, 1, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_10 : (((chunkList 10 62 [0, 2, 1, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_11 : (((chunkList 10 62 [0, 2, 1, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_12 : (((chunkList 10 62 [0, 2, 1, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_13 : (((chunkList 10 62 [0, 2, 1, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_14 : (((chunkList 10 62 [0, 2, 1, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_15 : (((chunkList 10 62 [0, 2, 1, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_16 : (((chunkList 10 62 [0, 2, 1, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_17 : (((chunkList 10 62 [0, 2, 1, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_18 : (((chunkList 10 62 [0, 2, 1, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_19 : (((chunkList 10 62 [0, 2, 1, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_20 : (((chunkList 10 62 [0, 2, 1, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_21 : (((chunkList 10 62 [0, 2, 1, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_22 : (((chunkList 10 62 [0, 2, 1, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_23 : (((chunkList 10 62 [0, 2, 1, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_24 : (((chunkList 10 62 [0, 2, 1, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_25 : (((chunkList 10 62 [0, 2, 1, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_26 : (((chunkList 10 62 [0, 2, 1, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_27 : (((chunkList 10 62 [0, 2, 1, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_28 : (((chunkList 10 62 [0, 2, 1, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_29 : (((chunkList 10 62 [0, 2, 1, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_30 : (((chunkList 10 62 [0, 2, 1, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_31 : (((chunkList 10 62 [0, 2, 1, 3]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_32 : (((chunkList 10 62 [0, 2, 1, 3]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_33 : (((chunkList 10 62 [0, 2, 1, 3]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_34 : (((chunkList 10 62 [0, 2, 1, 3]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_35 : (((chunkList 10 62 [0, 2, 1, 3]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_36 : (((chunkList 10 62 [0, 2, 1, 3]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_37 : (((chunkList 10 62 [0, 2, 1, 3]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_38 : (((chunkList 10 62 [0, 2, 1, 3]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_39 : (((chunkList 10 62 [0, 2, 1, 3]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_40 : (((chunkList 10 62 [0, 2, 1, 3]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_41 : (((chunkList 10 62 [0, 2, 1, 3]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_42 : (((chunkList 10 62 [0, 2, 1, 3]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_43 : (((chunkList 10 62 [0, 2, 1, 3]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_44 : (((chunkList 10 62 [0, 2, 1, 3]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_45 : (((chunkList 10 62 [0, 2, 1, 3]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_46 : (((chunkList 10 62 [0, 2, 1, 3]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_47 : (((chunkList 10 62 [0, 2, 1, 3]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_48 : (((chunkList 10 62 [0, 2, 1, 3]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_49 : (((chunkList 10 62 [0, 2, 1, 3]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_50 : (((chunkList 10 62 [0, 2, 1, 3]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_51 : (((chunkList 10 62 [0, 2, 1, 3]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_52 : (((chunkList 10 62 [0, 2, 1, 3]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_53 : (((chunkList 10 62 [0, 2, 1, 3]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_54 : (((chunkList 10 62 [0, 2, 1, 3]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_55 : (((chunkList 10 62 [0, 2, 1, 3]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_56 : (((chunkList 10 62 [0, 2, 1, 3]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_57 : (((chunkList 10 62 [0, 2, 1, 3]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_58 : (((chunkList 10 62 [0, 2, 1, 3]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_59 : (((chunkList 10 62 [0, 2, 1, 3]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_60 : (((chunkList 10 62 [0, 2, 1, 3]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_61 : (((chunkList 10 62 [0, 2, 1, 3]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_62 : (((chunkList 10 62 [0, 2, 1, 3]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_63 : (((chunkList 10 62 [0, 2, 1, 3]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_64 : (((chunkList 10 62 [0, 2, 1, 3]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_65 : (((chunkList 10 62 [0, 2, 1, 3]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_66 : (((chunkList 10 62 [0, 2, 1, 3]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_67 : (((chunkList 10 62 [0, 2, 1, 3]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_68 : (((chunkList 10 62 [0, 2, 1, 3]).drop (68 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_69 : (((chunkList 10 62 [0, 2, 1, 3]).drop (69 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_70 : (((chunkList 10 62 [0, 2, 1, 3]).drop (70 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_71 : (((chunkList 10 62 [0, 2, 1, 3]).drop (71 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_72 : (((chunkList 10 62 [0, 2, 1, 3]).drop (72 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_73 : (((chunkList 10 62 [0, 2, 1, 3]).drop (73 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_74 : (((chunkList 10 62 [0, 2, 1, 3]).drop (74 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_75 : (((chunkList 10 62 [0, 2, 1, 3]).drop (75 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_76 : (((chunkList 10 62 [0, 2, 1, 3]).drop (76 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_77 : (((chunkList 10 62 [0, 2, 1, 3]).drop (77 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_78 : (((chunkList 10 62 [0, 2, 1, 3]).drop (78 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_79 : (((chunkList 10 62 [0, 2, 1, 3]).drop (79 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_80 : (((chunkList 10 62 [0, 2, 1, 3]).drop (80 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_81 : (((chunkList 10 62 [0, 2, 1, 3]).drop (81 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_82 : (((chunkList 10 62 [0, 2, 1, 3]).drop (82 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_83 : (((chunkList 10 62 [0, 2, 1, 3]).drop (83 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_84 : (((chunkList 10 62 [0, 2, 1, 3]).drop (84 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53_85 : (((chunkList 10 62 [0, 2, 1, 3]).drop (85 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_53 : (((permsInBallAux 4 0 62 (List.range 10)).drop 53).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 53).take 1 = [[0, 2, 1, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 86 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_53_0
    · exact ball11_pre_53_1
    · exact ball11_pre_53_2
    · exact ball11_pre_53_3
    · exact ball11_pre_53_4
    · exact ball11_pre_53_5
    · exact ball11_pre_53_6
    · exact ball11_pre_53_7
    · exact ball11_pre_53_8
    · exact ball11_pre_53_9
    · exact ball11_pre_53_10
    · exact ball11_pre_53_11
    · exact ball11_pre_53_12
    · exact ball11_pre_53_13
    · exact ball11_pre_53_14
    · exact ball11_pre_53_15
    · exact ball11_pre_53_16
    · exact ball11_pre_53_17
    · exact ball11_pre_53_18
    · exact ball11_pre_53_19
    · exact ball11_pre_53_20
    · exact ball11_pre_53_21
    · exact ball11_pre_53_22
    · exact ball11_pre_53_23
    · exact ball11_pre_53_24
    · exact ball11_pre_53_25
    · exact ball11_pre_53_26
    · exact ball11_pre_53_27
    · exact ball11_pre_53_28
    · exact ball11_pre_53_29
    · exact ball11_pre_53_30
    · exact ball11_pre_53_31
    · exact ball11_pre_53_32
    · exact ball11_pre_53_33
    · exact ball11_pre_53_34
    · exact ball11_pre_53_35
    · exact ball11_pre_53_36
    · exact ball11_pre_53_37
    · exact ball11_pre_53_38
    · exact ball11_pre_53_39
    · exact ball11_pre_53_40
    · exact ball11_pre_53_41
    · exact ball11_pre_53_42
    · exact ball11_pre_53_43
    · exact ball11_pre_53_44
    · exact ball11_pre_53_45
    · exact ball11_pre_53_46
    · exact ball11_pre_53_47
    · exact ball11_pre_53_48
    · exact ball11_pre_53_49
    · exact ball11_pre_53_50
    · exact ball11_pre_53_51
    · exact ball11_pre_53_52
    · exact ball11_pre_53_53
    · exact ball11_pre_53_54
    · exact ball11_pre_53_55
    · exact ball11_pre_53_56
    · exact ball11_pre_53_57
    · exact ball11_pre_53_58
    · exact ball11_pre_53_59
    · exact ball11_pre_53_60
    · exact ball11_pre_53_61
    · exact ball11_pre_53_62
    · exact ball11_pre_53_63
    · exact ball11_pre_53_64
    · exact ball11_pre_53_65
    · exact ball11_pre_53_66
    · exact ball11_pre_53_67
    · exact ball11_pre_53_68
    · exact ball11_pre_53_69
    · exact ball11_pre_53_70
    · exact ball11_pre_53_71
    · exact ball11_pre_53_72
    · exact ball11_pre_53_73
    · exact ball11_pre_53_74
    · exact ball11_pre_53_75
    · exact ball11_pre_53_76
    · exact ball11_pre_53_77
    · exact ball11_pre_53_78
    · exact ball11_pre_53_79
    · exact ball11_pre_53_80
    · exact ball11_pre_53_81
    · exact ball11_pre_53_82
    · exact ball11_pre_53_83
    · exact ball11_pre_53_84
    · exact ball11_pre_53_85
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_0 : (((chunkList 10 62 [0, 2, 4, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_1 : (((chunkList 10 62 [0, 2, 4, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_2 : (((chunkList 10 62 [0, 2, 4, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_3 : (((chunkList 10 62 [0, 2, 4, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_4 : (((chunkList 10 62 [0, 2, 4, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_5 : (((chunkList 10 62 [0, 2, 4, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_6 : (((chunkList 10 62 [0, 2, 4, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_7 : (((chunkList 10 62 [0, 2, 4, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_8 : (((chunkList 10 62 [0, 2, 4, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_9 : (((chunkList 10 62 [0, 2, 4, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_10 : (((chunkList 10 62 [0, 2, 4, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_11 : (((chunkList 10 62 [0, 2, 4, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_12 : (((chunkList 10 62 [0, 2, 4, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_13 : (((chunkList 10 62 [0, 2, 4, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_14 : (((chunkList 10 62 [0, 2, 4, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_15 : (((chunkList 10 62 [0, 2, 4, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_16 : (((chunkList 10 62 [0, 2, 4, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_17 : (((chunkList 10 62 [0, 2, 4, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_18 : (((chunkList 10 62 [0, 2, 4, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_19 : (((chunkList 10 62 [0, 2, 4, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_20 : (((chunkList 10 62 [0, 2, 4, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_21 : (((chunkList 10 62 [0, 2, 4, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_22 : (((chunkList 10 62 [0, 2, 4, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_23 : (((chunkList 10 62 [0, 2, 4, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_24 : (((chunkList 10 62 [0, 2, 4, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_25 : (((chunkList 10 62 [0, 2, 4, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_26 : (((chunkList 10 62 [0, 2, 4, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_27 : (((chunkList 10 62 [0, 2, 4, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_28 : (((chunkList 10 62 [0, 2, 4, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_29 : (((chunkList 10 62 [0, 2, 4, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_30 : (((chunkList 10 62 [0, 2, 4, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_31 : (((chunkList 10 62 [0, 2, 4, 3]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_32 : (((chunkList 10 62 [0, 2, 4, 3]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_33 : (((chunkList 10 62 [0, 2, 4, 3]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_34 : (((chunkList 10 62 [0, 2, 4, 3]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_35 : (((chunkList 10 62 [0, 2, 4, 3]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_36 : (((chunkList 10 62 [0, 2, 4, 3]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_37 : (((chunkList 10 62 [0, 2, 4, 3]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_38 : (((chunkList 10 62 [0, 2, 4, 3]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_39 : (((chunkList 10 62 [0, 2, 4, 3]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_40 : (((chunkList 10 62 [0, 2, 4, 3]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_41 : (((chunkList 10 62 [0, 2, 4, 3]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_42 : (((chunkList 10 62 [0, 2, 4, 3]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68_43 : (((chunkList 10 62 [0, 2, 4, 3]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_68 : (((permsInBallAux 4 0 62 (List.range 10)).drop 68).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 68).take 1 = [[0, 2, 4, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 44 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_68_0
    · exact ball11_pre_68_1
    · exact ball11_pre_68_2
    · exact ball11_pre_68_3
    · exact ball11_pre_68_4
    · exact ball11_pre_68_5
    · exact ball11_pre_68_6
    · exact ball11_pre_68_7
    · exact ball11_pre_68_8
    · exact ball11_pre_68_9
    · exact ball11_pre_68_10
    · exact ball11_pre_68_11
    · exact ball11_pre_68_12
    · exact ball11_pre_68_13
    · exact ball11_pre_68_14
    · exact ball11_pre_68_15
    · exact ball11_pre_68_16
    · exact ball11_pre_68_17
    · exact ball11_pre_68_18
    · exact ball11_pre_68_19
    · exact ball11_pre_68_20
    · exact ball11_pre_68_21
    · exact ball11_pre_68_22
    · exact ball11_pre_68_23
    · exact ball11_pre_68_24
    · exact ball11_pre_68_25
    · exact ball11_pre_68_26
    · exact ball11_pre_68_27
    · exact ball11_pre_68_28
    · exact ball11_pre_68_29
    · exact ball11_pre_68_30
    · exact ball11_pre_68_31
    · exact ball11_pre_68_32
    · exact ball11_pre_68_33
    · exact ball11_pre_68_34
    · exact ball11_pre_68_35
    · exact ball11_pre_68_36
    · exact ball11_pre_68_37
    · exact ball11_pre_68_38
    · exact ball11_pre_68_39
    · exact ball11_pre_68_40
    · exact ball11_pre_68_41
    · exact ball11_pre_68_42
    · exact ball11_pre_68_43
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96_0 : (((chunkList 10 62 [0, 2, 8, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96_1 : (((chunkList 10 62 [0, 2, 8, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96_2 : (((chunkList 10 62 [0, 2, 8, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96_3 : (((chunkList 10 62 [0, 2, 8, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96_4 : (((chunkList 10 62 [0, 2, 8, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_96 : (((permsInBallAux 4 0 62 (List.range 10)).drop 96).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 96).take 1 = [[0, 2, 8, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_96_0
    · exact ball11_pre_96_1
    · exact ball11_pre_96_2
    · exact ball11_pre_96_3
    · exact ball11_pre_96_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_0 : (((chunkList 10 62 [0, 3, 1, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_1 : (((chunkList 10 62 [0, 3, 1, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_2 : (((chunkList 10 62 [0, 3, 1, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_3 : (((chunkList 10 62 [0, 3, 1, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_4 : (((chunkList 10 62 [0, 3, 1, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_5 : (((chunkList 10 62 [0, 3, 1, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_6 : (((chunkList 10 62 [0, 3, 1, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_7 : (((chunkList 10 62 [0, 3, 1, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_8 : (((chunkList 10 62 [0, 3, 1, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_9 : (((chunkList 10 62 [0, 3, 1, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_10 : (((chunkList 10 62 [0, 3, 1, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_11 : (((chunkList 10 62 [0, 3, 1, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_12 : (((chunkList 10 62 [0, 3, 1, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_13 : (((chunkList 10 62 [0, 3, 1, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_14 : (((chunkList 10 62 [0, 3, 1, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_15 : (((chunkList 10 62 [0, 3, 1, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_16 : (((chunkList 10 62 [0, 3, 1, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_17 : (((chunkList 10 62 [0, 3, 1, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_18 : (((chunkList 10 62 [0, 3, 1, 5]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_19 : (((chunkList 10 62 [0, 3, 1, 5]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_20 : (((chunkList 10 62 [0, 3, 1, 5]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_21 : (((chunkList 10 62 [0, 3, 1, 5]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_22 : (((chunkList 10 62 [0, 3, 1, 5]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_23 : (((chunkList 10 62 [0, 3, 1, 5]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_24 : (((chunkList 10 62 [0, 3, 1, 5]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_25 : (((chunkList 10 62 [0, 3, 1, 5]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_26 : (((chunkList 10 62 [0, 3, 1, 5]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_27 : (((chunkList 10 62 [0, 3, 1, 5]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_28 : (((chunkList 10 62 [0, 3, 1, 5]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_29 : (((chunkList 10 62 [0, 3, 1, 5]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_30 : (((chunkList 10 62 [0, 3, 1, 5]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_31 : (((chunkList 10 62 [0, 3, 1, 5]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_32 : (((chunkList 10 62 [0, 3, 1, 5]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_33 : (((chunkList 10 62 [0, 3, 1, 5]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_34 : (((chunkList 10 62 [0, 3, 1, 5]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_35 : (((chunkList 10 62 [0, 3, 1, 5]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_36 : (((chunkList 10 62 [0, 3, 1, 5]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_37 : (((chunkList 10 62 [0, 3, 1, 5]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_38 : (((chunkList 10 62 [0, 3, 1, 5]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_39 : (((chunkList 10 62 [0, 3, 1, 5]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_40 : (((chunkList 10 62 [0, 3, 1, 5]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_41 : (((chunkList 10 62 [0, 3, 1, 5]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_42 : (((chunkList 10 62 [0, 3, 1, 5]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_43 : (((chunkList 10 62 [0, 3, 1, 5]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_44 : (((chunkList 10 62 [0, 3, 1, 5]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_45 : (((chunkList 10 62 [0, 3, 1, 5]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108_46 : (((chunkList 10 62 [0, 3, 1, 5]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_108 : (((permsInBallAux 4 0 62 (List.range 10)).drop 108).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 108).take 1 = [[0, 3, 1, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 47 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_108_0
    · exact ball11_pre_108_1
    · exact ball11_pre_108_2
    · exact ball11_pre_108_3
    · exact ball11_pre_108_4
    · exact ball11_pre_108_5
    · exact ball11_pre_108_6
    · exact ball11_pre_108_7
    · exact ball11_pre_108_8
    · exact ball11_pre_108_9
    · exact ball11_pre_108_10
    · exact ball11_pre_108_11
    · exact ball11_pre_108_12
    · exact ball11_pre_108_13
    · exact ball11_pre_108_14
    · exact ball11_pre_108_15
    · exact ball11_pre_108_16
    · exact ball11_pre_108_17
    · exact ball11_pre_108_18
    · exact ball11_pre_108_19
    · exact ball11_pre_108_20
    · exact ball11_pre_108_21
    · exact ball11_pre_108_22
    · exact ball11_pre_108_23
    · exact ball11_pre_108_24
    · exact ball11_pre_108_25
    · exact ball11_pre_108_26
    · exact ball11_pre_108_27
    · exact ball11_pre_108_28
    · exact ball11_pre_108_29
    · exact ball11_pre_108_30
    · exact ball11_pre_108_31
    · exact ball11_pre_108_32
    · exact ball11_pre_108_33
    · exact ball11_pre_108_34
    · exact ball11_pre_108_35
    · exact ball11_pre_108_36
    · exact ball11_pre_108_37
    · exact ball11_pre_108_38
    · exact ball11_pre_108_39
    · exact ball11_pre_108_40
    · exact ball11_pre_108_41
    · exact ball11_pre_108_42
    · exact ball11_pre_108_43
    · exact ball11_pre_108_44
    · exact ball11_pre_108_45
    · exact ball11_pre_108_46
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_156 : (((permsInBallAux 4 0 62 (List.range 10)).drop 156).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_170_0 : (((chunkList 10 62 [0, 4, 2, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_170_1 : (((chunkList 10 62 [0, 4, 2, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_170_2 : (((chunkList 10 62 [0, 4, 2, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_170_3 : (((chunkList 10 62 [0, 4, 2, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_170 : (((permsInBallAux 4 0 62 (List.range 10)).drop 170).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 170).take 1 = [[0, 4, 2, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_170_0
    · exact ball11_pre_170_1
    · exact ball11_pre_170_2
    · exact ball11_pre_170_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_177_0 : (((chunkList 10 62 [0, 4, 3, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_177_1 : (((chunkList 10 62 [0, 4, 3, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_177 : (((permsInBallAux 4 0 62 (List.range 10)).drop 177).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 177).take 1 = [[0, 4, 3, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_177_0
    · exact ball11_pre_177_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_0 : (((chunkList 10 62 [0, 4, 5, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_1 : (((chunkList 10 62 [0, 4, 5, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_2 : (((chunkList 10 62 [0, 4, 5, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_3 : (((chunkList 10 62 [0, 4, 5, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_4 : (((chunkList 10 62 [0, 4, 5, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_5 : (((chunkList 10 62 [0, 4, 5, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_6 : (((chunkList 10 62 [0, 4, 5, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_7 : (((chunkList 10 62 [0, 4, 5, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_8 : (((chunkList 10 62 [0, 4, 5, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_9 : (((chunkList 10 62 [0, 4, 5, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_10 : (((chunkList 10 62 [0, 4, 5, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_11 : (((chunkList 10 62 [0, 4, 5, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_12 : (((chunkList 10 62 [0, 4, 5, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_13 : (((chunkList 10 62 [0, 4, 5, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_14 : (((chunkList 10 62 [0, 4, 5, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_15 : (((chunkList 10 62 [0, 4, 5, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_16 : (((chunkList 10 62 [0, 4, 5, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180_17 : (((chunkList 10 62 [0, 4, 5, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_180 : (((permsInBallAux 4 0 62 (List.range 10)).drop 180).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 180).take 1 = [[0, 4, 5, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 18 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_180_0
    · exact ball11_pre_180_1
    · exact ball11_pre_180_2
    · exact ball11_pre_180_3
    · exact ball11_pre_180_4
    · exact ball11_pre_180_5
    · exact ball11_pre_180_6
    · exact ball11_pre_180_7
    · exact ball11_pre_180_8
    · exact ball11_pre_180_9
    · exact ball11_pre_180_10
    · exact ball11_pre_180_11
    · exact ball11_pre_180_12
    · exact ball11_pre_180_13
    · exact ball11_pre_180_14
    · exact ball11_pre_180_15
    · exact ball11_pre_180_16
    · exact ball11_pre_180_17
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_0 : (((chunkList 10 62 [0, 5, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_1 : (((chunkList 10 62 [0, 5, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_2 : (((chunkList 10 62 [0, 5, 1, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_3 : (((chunkList 10 62 [0, 5, 1, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_4 : (((chunkList 10 62 [0, 5, 1, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_5 : (((chunkList 10 62 [0, 5, 1, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_6 : (((chunkList 10 62 [0, 5, 1, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_7 : (((chunkList 10 62 [0, 5, 1, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_8 : (((chunkList 10 62 [0, 5, 1, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_9 : (((chunkList 10 62 [0, 5, 1, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_10 : (((chunkList 10 62 [0, 5, 1, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_11 : (((chunkList 10 62 [0, 5, 1, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_12 : (((chunkList 10 62 [0, 5, 1, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_13 : (((chunkList 10 62 [0, 5, 1, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_14 : (((chunkList 10 62 [0, 5, 1, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_15 : (((chunkList 10 62 [0, 5, 1, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_16 : (((chunkList 10 62 [0, 5, 1, 4]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_17 : (((chunkList 10 62 [0, 5, 1, 4]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_18 : (((chunkList 10 62 [0, 5, 1, 4]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_19 : (((chunkList 10 62 [0, 5, 1, 4]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_20 : (((chunkList 10 62 [0, 5, 1, 4]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_21 : (((chunkList 10 62 [0, 5, 1, 4]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_22 : (((chunkList 10 62 [0, 5, 1, 4]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_23 : (((chunkList 10 62 [0, 5, 1, 4]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_24 : (((chunkList 10 62 [0, 5, 1, 4]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211_25 : (((chunkList 10 62 [0, 5, 1, 4]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_211 : (((permsInBallAux 4 0 62 (List.range 10)).drop 211).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 211).take 1 = [[0, 5, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 26 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_211_0
    · exact ball11_pre_211_1
    · exact ball11_pre_211_2
    · exact ball11_pre_211_3
    · exact ball11_pre_211_4
    · exact ball11_pre_211_5
    · exact ball11_pre_211_6
    · exact ball11_pre_211_7
    · exact ball11_pre_211_8
    · exact ball11_pre_211_9
    · exact ball11_pre_211_10
    · exact ball11_pre_211_11
    · exact ball11_pre_211_12
    · exact ball11_pre_211_13
    · exact ball11_pre_211_14
    · exact ball11_pre_211_15
    · exact ball11_pre_211_16
    · exact ball11_pre_211_17
    · exact ball11_pre_211_18
    · exact ball11_pre_211_19
    · exact ball11_pre_211_20
    · exact ball11_pre_211_21
    · exact ball11_pre_211_22
    · exact ball11_pre_211_23
    · exact ball11_pre_211_24
    · exact ball11_pre_211_25
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_0 : (((chunkList 10 62 [0, 5, 3, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_1 : (((chunkList 10 62 [0, 5, 3, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_2 : (((chunkList 10 62 [0, 5, 3, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_3 : (((chunkList 10 62 [0, 5, 3, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_4 : (((chunkList 10 62 [0, 5, 3, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_5 : (((chunkList 10 62 [0, 5, 3, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_6 : (((chunkList 10 62 [0, 5, 3, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_7 : (((chunkList 10 62 [0, 5, 3, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_8 : (((chunkList 10 62 [0, 5, 3, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_9 : (((chunkList 10 62 [0, 5, 3, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_10 : (((chunkList 10 62 [0, 5, 3, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_11 : (((chunkList 10 62 [0, 5, 3, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_12 : (((chunkList 10 62 [0, 5, 3, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_13 : (((chunkList 10 62 [0, 5, 3, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_14 : (((chunkList 10 62 [0, 5, 3, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_15 : (((chunkList 10 62 [0, 5, 3, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_16 : (((chunkList 10 62 [0, 5, 3, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_17 : (((chunkList 10 62 [0, 5, 3, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_18 : (((chunkList 10 62 [0, 5, 3, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_19 : (((chunkList 10 62 [0, 5, 3, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_20 : (((chunkList 10 62 [0, 5, 3, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_21 : (((chunkList 10 62 [0, 5, 3, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224_22 : (((chunkList 10 62 [0, 5, 3, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_224 : (((permsInBallAux 4 0 62 (List.range 10)).drop 224).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 224).take 1 = [[0, 5, 3, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 23 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_224_0
    · exact ball11_pre_224_1
    · exact ball11_pre_224_2
    · exact ball11_pre_224_3
    · exact ball11_pre_224_4
    · exact ball11_pre_224_5
    · exact ball11_pre_224_6
    · exact ball11_pre_224_7
    · exact ball11_pre_224_8
    · exact ball11_pre_224_9
    · exact ball11_pre_224_10
    · exact ball11_pre_224_11
    · exact ball11_pre_224_12
    · exact ball11_pre_224_13
    · exact ball11_pre_224_14
    · exact ball11_pre_224_15
    · exact ball11_pre_224_16
    · exact ball11_pre_224_17
    · exact ball11_pre_224_18
    · exact ball11_pre_224_19
    · exact ball11_pre_224_20
    · exact ball11_pre_224_21
    · exact ball11_pre_224_22
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_235 : (((permsInBallAux 4 0 62 (List.range 10)).drop 235).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_287 : (((permsInBallAux 4 0 62 (List.range 10)).drop 287).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_330 : (((permsInBallAux 4 0 62 (List.range 10)).drop 330).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_333 : (((permsInBallAux 4 0 62 (List.range 10)).drop 333).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_402 : (((permsInBallAux 4 0 62 (List.range 10)).drop 402).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_0 : (((chunkList 10 62 [1, 2, 4, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_1 : (((chunkList 10 62 [1, 2, 4, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_2 : (((chunkList 10 62 [1, 2, 4, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_3 : (((chunkList 10 62 [1, 2, 4, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_4 : (((chunkList 10 62 [1, 2, 4, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_5 : (((chunkList 10 62 [1, 2, 4, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_6 : (((chunkList 10 62 [1, 2, 4, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_7 : (((chunkList 10 62 [1, 2, 4, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_8 : (((chunkList 10 62 [1, 2, 4, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_9 : (((chunkList 10 62 [1, 2, 4, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_10 : (((chunkList 10 62 [1, 2, 4, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_11 : (((chunkList 10 62 [1, 2, 4, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_12 : (((chunkList 10 62 [1, 2, 4, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_13 : (((chunkList 10 62 [1, 2, 4, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_14 : (((chunkList 10 62 [1, 2, 4, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_15 : (((chunkList 10 62 [1, 2, 4, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_16 : (((chunkList 10 62 [1, 2, 4, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_17 : (((chunkList 10 62 [1, 2, 4, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_18 : (((chunkList 10 62 [1, 2, 4, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_19 : (((chunkList 10 62 [1, 2, 4, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_20 : (((chunkList 10 62 [1, 2, 4, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_21 : (((chunkList 10 62 [1, 2, 4, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_22 : (((chunkList 10 62 [1, 2, 4, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_23 : (((chunkList 10 62 [1, 2, 4, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_24 : (((chunkList 10 62 [1, 2, 4, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_25 : (((chunkList 10 62 [1, 2, 4, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_26 : (((chunkList 10 62 [1, 2, 4, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_27 : (((chunkList 10 62 [1, 2, 4, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_28 : (((chunkList 10 62 [1, 2, 4, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_29 : (((chunkList 10 62 [1, 2, 4, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_30 : (((chunkList 10 62 [1, 2, 4, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_31 : (((chunkList 10 62 [1, 2, 4, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_32 : (((chunkList 10 62 [1, 2, 4, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_33 : (((chunkList 10 62 [1, 2, 4, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_34 : (((chunkList 10 62 [1, 2, 4, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_35 : (((chunkList 10 62 [1, 2, 4, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_36 : (((chunkList 10 62 [1, 2, 4, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_37 : (((chunkList 10 62 [1, 2, 4, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_38 : (((chunkList 10 62 [1, 2, 4, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_39 : (((chunkList 10 62 [1, 2, 4, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_40 : (((chunkList 10 62 [1, 2, 4, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_41 : (((chunkList 10 62 [1, 2, 4, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_42 : (((chunkList 10 62 [1, 2, 4, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_43 : (((chunkList 10 62 [1, 2, 4, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_44 : (((chunkList 10 62 [1, 2, 4, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_45 : (((chunkList 10 62 [1, 2, 4, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_46 : (((chunkList 10 62 [1, 2, 4, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_47 : (((chunkList 10 62 [1, 2, 4, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_48 : (((chunkList 10 62 [1, 2, 4, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_49 : (((chunkList 10 62 [1, 2, 4, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_50 : (((chunkList 10 62 [1, 2, 4, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_51 : (((chunkList 10 62 [1, 2, 4, 0]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_52 : (((chunkList 10 62 [1, 2, 4, 0]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_53 : (((chunkList 10 62 [1, 2, 4, 0]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_54 : (((chunkList 10 62 [1, 2, 4, 0]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_55 : (((chunkList 10 62 [1, 2, 4, 0]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_56 : (((chunkList 10 62 [1, 2, 4, 0]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417_57 : (((chunkList 10 62 [1, 2, 4, 0]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_417 : (((permsInBallAux 4 0 62 (List.range 10)).drop 417).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 417).take 1 = [[1, 2, 4, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 58 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_417_0
    · exact ball11_pre_417_1
    · exact ball11_pre_417_2
    · exact ball11_pre_417_3
    · exact ball11_pre_417_4
    · exact ball11_pre_417_5
    · exact ball11_pre_417_6
    · exact ball11_pre_417_7
    · exact ball11_pre_417_8
    · exact ball11_pre_417_9
    · exact ball11_pre_417_10
    · exact ball11_pre_417_11
    · exact ball11_pre_417_12
    · exact ball11_pre_417_13
    · exact ball11_pre_417_14
    · exact ball11_pre_417_15
    · exact ball11_pre_417_16
    · exact ball11_pre_417_17
    · exact ball11_pre_417_18
    · exact ball11_pre_417_19
    · exact ball11_pre_417_20
    · exact ball11_pre_417_21
    · exact ball11_pre_417_22
    · exact ball11_pre_417_23
    · exact ball11_pre_417_24
    · exact ball11_pre_417_25
    · exact ball11_pre_417_26
    · exact ball11_pre_417_27
    · exact ball11_pre_417_28
    · exact ball11_pre_417_29
    · exact ball11_pre_417_30
    · exact ball11_pre_417_31
    · exact ball11_pre_417_32
    · exact ball11_pre_417_33
    · exact ball11_pre_417_34
    · exact ball11_pre_417_35
    · exact ball11_pre_417_36
    · exact ball11_pre_417_37
    · exact ball11_pre_417_38
    · exact ball11_pre_417_39
    · exact ball11_pre_417_40
    · exact ball11_pre_417_41
    · exact ball11_pre_417_42
    · exact ball11_pre_417_43
    · exact ball11_pre_417_44
    · exact ball11_pre_417_45
    · exact ball11_pre_417_46
    · exact ball11_pre_417_47
    · exact ball11_pre_417_48
    · exact ball11_pre_417_49
    · exact ball11_pre_417_50
    · exact ball11_pre_417_51
    · exact ball11_pre_417_52
    · exact ball11_pre_417_53
    · exact ball11_pre_417_54
    · exact ball11_pre_417_55
    · exact ball11_pre_417_56
    · exact ball11_pre_417_57
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_0 : (((chunkList 10 62 [1, 2, 4, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_1 : (((chunkList 10 62 [1, 2, 4, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_2 : (((chunkList 10 62 [1, 2, 4, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_3 : (((chunkList 10 62 [1, 2, 4, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_4 : (((chunkList 10 62 [1, 2, 4, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_5 : (((chunkList 10 62 [1, 2, 4, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_6 : (((chunkList 10 62 [1, 2, 4, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_7 : (((chunkList 10 62 [1, 2, 4, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_8 : (((chunkList 10 62 [1, 2, 4, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_9 : (((chunkList 10 62 [1, 2, 4, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_10 : (((chunkList 10 62 [1, 2, 4, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_11 : (((chunkList 10 62 [1, 2, 4, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_12 : (((chunkList 10 62 [1, 2, 4, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_13 : (((chunkList 10 62 [1, 2, 4, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_14 : (((chunkList 10 62 [1, 2, 4, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_15 : (((chunkList 10 62 [1, 2, 4, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_16 : (((chunkList 10 62 [1, 2, 4, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_17 : (((chunkList 10 62 [1, 2, 4, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_18 : (((chunkList 10 62 [1, 2, 4, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_19 : (((chunkList 10 62 [1, 2, 4, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_20 : (((chunkList 10 62 [1, 2, 4, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_21 : (((chunkList 10 62 [1, 2, 4, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_22 : (((chunkList 10 62 [1, 2, 4, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_23 : (((chunkList 10 62 [1, 2, 4, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_24 : (((chunkList 10 62 [1, 2, 4, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_25 : (((chunkList 10 62 [1, 2, 4, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_26 : (((chunkList 10 62 [1, 2, 4, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_27 : (((chunkList 10 62 [1, 2, 4, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_28 : (((chunkList 10 62 [1, 2, 4, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_29 : (((chunkList 10 62 [1, 2, 4, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418_30 : (((chunkList 10 62 [1, 2, 4, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_418 : (((permsInBallAux 4 0 62 (List.range 10)).drop 418).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 418).take 1 = [[1, 2, 4, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 31 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_418_0
    · exact ball11_pre_418_1
    · exact ball11_pre_418_2
    · exact ball11_pre_418_3
    · exact ball11_pre_418_4
    · exact ball11_pre_418_5
    · exact ball11_pre_418_6
    · exact ball11_pre_418_7
    · exact ball11_pre_418_8
    · exact ball11_pre_418_9
    · exact ball11_pre_418_10
    · exact ball11_pre_418_11
    · exact ball11_pre_418_12
    · exact ball11_pre_418_13
    · exact ball11_pre_418_14
    · exact ball11_pre_418_15
    · exact ball11_pre_418_16
    · exact ball11_pre_418_17
    · exact ball11_pre_418_18
    · exact ball11_pre_418_19
    · exact ball11_pre_418_20
    · exact ball11_pre_418_21
    · exact ball11_pre_418_22
    · exact ball11_pre_418_23
    · exact ball11_pre_418_24
    · exact ball11_pre_418_25
    · exact ball11_pre_418_26
    · exact ball11_pre_418_27
    · exact ball11_pre_418_28
    · exact ball11_pre_418_29
    · exact ball11_pre_418_30
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_473_0 : (((chunkList 10 62 [1, 3, 4, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_473_1 : (((chunkList 10 62 [1, 3, 4, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_473_2 : (((chunkList 10 62 [1, 3, 4, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_473 : (((permsInBallAux 4 0 62 (List.range 10)).drop 473).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 473).take 1 = [[1, 3, 4, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_473_0
    · exact ball11_pre_473_1
    · exact ball11_pre_473_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_0 : (((chunkList 10 62 [1, 3, 6, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_1 : (((chunkList 10 62 [1, 3, 6, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_2 : (((chunkList 10 62 [1, 3, 6, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_3 : (((chunkList 10 62 [1, 3, 6, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_4 : (((chunkList 10 62 [1, 3, 6, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_5 : (((chunkList 10 62 [1, 3, 6, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_6 : (((chunkList 10 62 [1, 3, 6, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_7 : (((chunkList 10 62 [1, 3, 6, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_8 : (((chunkList 10 62 [1, 3, 6, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484_9 : (((chunkList 10 62 [1, 3, 6, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_484 : (((permsInBallAux 4 0 62 (List.range 10)).drop 484).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 484).take 1 = [[1, 3, 6, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 10 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_484_0
    · exact ball11_pre_484_1
    · exact ball11_pre_484_2
    · exact ball11_pre_484_3
    · exact ball11_pre_484_4
    · exact ball11_pre_484_5
    · exact ball11_pre_484_6
    · exact ball11_pre_484_7
    · exact ball11_pre_484_8
    · exact ball11_pre_484_9
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_498 : (((permsInBallAux 4 0 62 (List.range 10)).drop 498).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_535_0 : (((chunkList 10 62 [1, 4, 6, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_535_1 : (((chunkList 10 62 [1, 4, 6, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_535_2 : (((chunkList 10 62 [1, 4, 6, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_535 : (((permsInBallAux 4 0 62 (List.range 10)).drop 535).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 535).take 1 = [[1, 4, 6, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_535_0
    · exact ball11_pre_535_1
    · exact ball11_pre_535_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_550 : (((permsInBallAux 4 0 62 (List.range 10)).drop 550).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_0 : (((chunkList 10 62 [1, 5, 0, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_1 : (((chunkList 10 62 [1, 5, 0, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_2 : (((chunkList 10 62 [1, 5, 0, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_3 : (((chunkList 10 62 [1, 5, 0, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_4 : (((chunkList 10 62 [1, 5, 0, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_5 : (((chunkList 10 62 [1, 5, 0, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_6 : (((chunkList 10 62 [1, 5, 0, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_7 : (((chunkList 10 62 [1, 5, 0, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_8 : (((chunkList 10 62 [1, 5, 0, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_9 : (((chunkList 10 62 [1, 5, 0, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_10 : (((chunkList 10 62 [1, 5, 0, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_11 : (((chunkList 10 62 [1, 5, 0, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_12 : (((chunkList 10 62 [1, 5, 0, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_13 : (((chunkList 10 62 [1, 5, 0, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_14 : (((chunkList 10 62 [1, 5, 0, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_15 : (((chunkList 10 62 [1, 5, 0, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_16 : (((chunkList 10 62 [1, 5, 0, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_17 : (((chunkList 10 62 [1, 5, 0, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_18 : (((chunkList 10 62 [1, 5, 0, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_19 : (((chunkList 10 62 [1, 5, 0, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_20 : (((chunkList 10 62 [1, 5, 0, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_21 : (((chunkList 10 62 [1, 5, 0, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_22 : (((chunkList 10 62 [1, 5, 0, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_23 : (((chunkList 10 62 [1, 5, 0, 2]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_24 : (((chunkList 10 62 [1, 5, 0, 2]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_25 : (((chunkList 10 62 [1, 5, 0, 2]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_26 : (((chunkList 10 62 [1, 5, 0, 2]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_27 : (((chunkList 10 62 [1, 5, 0, 2]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_28 : (((chunkList 10 62 [1, 5, 0, 2]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_29 : (((chunkList 10 62 [1, 5, 0, 2]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_30 : (((chunkList 10 62 [1, 5, 0, 2]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_31 : (((chunkList 10 62 [1, 5, 0, 2]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_32 : (((chunkList 10 62 [1, 5, 0, 2]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_33 : (((chunkList 10 62 [1, 5, 0, 2]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_34 : (((chunkList 10 62 [1, 5, 0, 2]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_35 : (((chunkList 10 62 [1, 5, 0, 2]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_36 : (((chunkList 10 62 [1, 5, 0, 2]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_37 : (((chunkList 10 62 [1, 5, 0, 2]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554_38 : (((chunkList 10 62 [1, 5, 0, 2]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_554 : (((permsInBallAux 4 0 62 (List.range 10)).drop 554).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 554).take 1 = [[1, 5, 0, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 39 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_554_0
    · exact ball11_pre_554_1
    · exact ball11_pre_554_2
    · exact ball11_pre_554_3
    · exact ball11_pre_554_4
    · exact ball11_pre_554_5
    · exact ball11_pre_554_6
    · exact ball11_pre_554_7
    · exact ball11_pre_554_8
    · exact ball11_pre_554_9
    · exact ball11_pre_554_10
    · exact ball11_pre_554_11
    · exact ball11_pre_554_12
    · exact ball11_pre_554_13
    · exact ball11_pre_554_14
    · exact ball11_pre_554_15
    · exact ball11_pre_554_16
    · exact ball11_pre_554_17
    · exact ball11_pre_554_18
    · exact ball11_pre_554_19
    · exact ball11_pre_554_20
    · exact ball11_pre_554_21
    · exact ball11_pre_554_22
    · exact ball11_pre_554_23
    · exact ball11_pre_554_24
    · exact ball11_pre_554_25
    · exact ball11_pre_554_26
    · exact ball11_pre_554_27
    · exact ball11_pre_554_28
    · exact ball11_pre_554_29
    · exact ball11_pre_554_30
    · exact ball11_pre_554_31
    · exact ball11_pre_554_32
    · exact ball11_pre_554_33
    · exact ball11_pre_554_34
    · exact ball11_pre_554_35
    · exact ball11_pre_554_36
    · exact ball11_pre_554_37
    · exact ball11_pre_554_38
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_565 : (((permsInBallAux 4 0 62 (List.range 10)).drop 565).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_595 : (((permsInBallAux 4 0 62 (List.range 10)).drop 595).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_644 : (((permsInBallAux 4 0 62 (List.range 10)).drop 644).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_673 : (((permsInBallAux 4 0 62 (List.range 10)).drop 673).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_0 : (((chunkList 10 62 [2, 0, 6, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_1 : (((chunkList 10 62 [2, 0, 6, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_2 : (((chunkList 10 62 [2, 0, 6, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_3 : (((chunkList 10 62 [2, 0, 6, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_4 : (((chunkList 10 62 [2, 0, 6, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_5 : (((chunkList 10 62 [2, 0, 6, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_6 : (((chunkList 10 62 [2, 0, 6, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_7 : (((chunkList 10 62 [2, 0, 6, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_8 : (((chunkList 10 62 [2, 0, 6, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_9 : (((chunkList 10 62 [2, 0, 6, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_10 : (((chunkList 10 62 [2, 0, 6, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_11 : (((chunkList 10 62 [2, 0, 6, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716_12 : (((chunkList 10 62 [2, 0, 6, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_716 : (((permsInBallAux 4 0 62 (List.range 10)).drop 716).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 716).take 1 = [[2, 0, 6, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 13 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_716_0
    · exact ball11_pre_716_1
    · exact ball11_pre_716_2
    · exact ball11_pre_716_3
    · exact ball11_pre_716_4
    · exact ball11_pre_716_5
    · exact ball11_pre_716_6
    · exact ball11_pre_716_7
    · exact ball11_pre_716_8
    · exact ball11_pre_716_9
    · exact ball11_pre_716_10
    · exact ball11_pre_716_11
    · exact ball11_pre_716_12
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_0 : (((chunkList 10 62 [2, 1, 0, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_1 : (((chunkList 10 62 [2, 1, 0, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_2 : (((chunkList 10 62 [2, 1, 0, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_3 : (((chunkList 10 62 [2, 1, 0, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_4 : (((chunkList 10 62 [2, 1, 0, 8]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_5 : (((chunkList 10 62 [2, 1, 0, 8]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_6 : (((chunkList 10 62 [2, 1, 0, 8]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_7 : (((chunkList 10 62 [2, 1, 0, 8]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_8 : (((chunkList 10 62 [2, 1, 0, 8]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_9 : (((chunkList 10 62 [2, 1, 0, 8]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_10 : (((chunkList 10 62 [2, 1, 0, 8]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_11 : (((chunkList 10 62 [2, 1, 0, 8]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_12 : (((chunkList 10 62 [2, 1, 0, 8]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_13 : (((chunkList 10 62 [2, 1, 0, 8]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_14 : (((chunkList 10 62 [2, 1, 0, 8]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_15 : (((chunkList 10 62 [2, 1, 0, 8]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_16 : (((chunkList 10 62 [2, 1, 0, 8]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_17 : (((chunkList 10 62 [2, 1, 0, 8]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_18 : (((chunkList 10 62 [2, 1, 0, 8]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_19 : (((chunkList 10 62 [2, 1, 0, 8]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742_20 : (((chunkList 10 62 [2, 1, 0, 8]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_742 : (((permsInBallAux 4 0 62 (List.range 10)).drop 742).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 742).take 1 = [[2, 1, 0, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 21 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_742_0
    · exact ball11_pre_742_1
    · exact ball11_pre_742_2
    · exact ball11_pre_742_3
    · exact ball11_pre_742_4
    · exact ball11_pre_742_5
    · exact ball11_pre_742_6
    · exact ball11_pre_742_7
    · exact ball11_pre_742_8
    · exact ball11_pre_742_9
    · exact ball11_pre_742_10
    · exact ball11_pre_742_11
    · exact ball11_pre_742_12
    · exact ball11_pre_742_13
    · exact ball11_pre_742_14
    · exact ball11_pre_742_15
    · exact ball11_pre_742_16
    · exact ball11_pre_742_17
    · exact ball11_pre_742_18
    · exact ball11_pre_742_19
    · exact ball11_pre_742_20
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_0 : (((chunkList 10 62 [2, 1, 0, 9]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_1 : (((chunkList 10 62 [2, 1, 0, 9]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_2 : (((chunkList 10 62 [2, 1, 0, 9]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_3 : (((chunkList 10 62 [2, 1, 0, 9]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_4 : (((chunkList 10 62 [2, 1, 0, 9]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_5 : (((chunkList 10 62 [2, 1, 0, 9]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_6 : (((chunkList 10 62 [2, 1, 0, 9]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743_7 : (((chunkList 10 62 [2, 1, 0, 9]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_743 : (((permsInBallAux 4 0 62 (List.range 10)).drop 743).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 743).take 1 = [[2, 1, 0, 9]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_743_0
    · exact ball11_pre_743_1
    · exact ball11_pre_743_2
    · exact ball11_pre_743_3
    · exact ball11_pre_743_4
    · exact ball11_pre_743_5
    · exact ball11_pre_743_6
    · exact ball11_pre_743_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_0 : (((chunkList 10 62 [2, 1, 4, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_1 : (((chunkList 10 62 [2, 1, 4, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_2 : (((chunkList 10 62 [2, 1, 4, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_3 : (((chunkList 10 62 [2, 1, 4, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_4 : (((chunkList 10 62 [2, 1, 4, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_5 : (((chunkList 10 62 [2, 1, 4, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_6 : (((chunkList 10 62 [2, 1, 4, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_7 : (((chunkList 10 62 [2, 1, 4, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_8 : (((chunkList 10 62 [2, 1, 4, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_9 : (((chunkList 10 62 [2, 1, 4, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_10 : (((chunkList 10 62 [2, 1, 4, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_11 : (((chunkList 10 62 [2, 1, 4, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_12 : (((chunkList 10 62 [2, 1, 4, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_13 : (((chunkList 10 62 [2, 1, 4, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_14 : (((chunkList 10 62 [2, 1, 4, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_15 : (((chunkList 10 62 [2, 1, 4, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_16 : (((chunkList 10 62 [2, 1, 4, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_17 : (((chunkList 10 62 [2, 1, 4, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_18 : (((chunkList 10 62 [2, 1, 4, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_19 : (((chunkList 10 62 [2, 1, 4, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_20 : (((chunkList 10 62 [2, 1, 4, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_21 : (((chunkList 10 62 [2, 1, 4, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_22 : (((chunkList 10 62 [2, 1, 4, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_23 : (((chunkList 10 62 [2, 1, 4, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_24 : (((chunkList 10 62 [2, 1, 4, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_25 : (((chunkList 10 62 [2, 1, 4, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_26 : (((chunkList 10 62 [2, 1, 4, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_27 : (((chunkList 10 62 [2, 1, 4, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752_28 : (((chunkList 10 62 [2, 1, 4, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_752 : (((permsInBallAux 4 0 62 (List.range 10)).drop 752).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 752).take 1 = [[2, 1, 4, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 29 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_752_0
    · exact ball11_pre_752_1
    · exact ball11_pre_752_2
    · exact ball11_pre_752_3
    · exact ball11_pre_752_4
    · exact ball11_pre_752_5
    · exact ball11_pre_752_6
    · exact ball11_pre_752_7
    · exact ball11_pre_752_8
    · exact ball11_pre_752_9
    · exact ball11_pre_752_10
    · exact ball11_pre_752_11
    · exact ball11_pre_752_12
    · exact ball11_pre_752_13
    · exact ball11_pre_752_14
    · exact ball11_pre_752_15
    · exact ball11_pre_752_16
    · exact ball11_pre_752_17
    · exact ball11_pre_752_18
    · exact ball11_pre_752_19
    · exact ball11_pre_752_20
    · exact ball11_pre_752_21
    · exact ball11_pre_752_22
    · exact ball11_pre_752_23
    · exact ball11_pre_752_24
    · exact ball11_pre_752_25
    · exact ball11_pre_752_26
    · exact ball11_pre_752_27
    · exact ball11_pre_752_28
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_0 : (((chunkList 10 62 [2, 1, 4, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_1 : (((chunkList 10 62 [2, 1, 4, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_2 : (((chunkList 10 62 [2, 1, 4, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_3 : (((chunkList 10 62 [2, 1, 4, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_4 : (((chunkList 10 62 [2, 1, 4, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_5 : (((chunkList 10 62 [2, 1, 4, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_6 : (((chunkList 10 62 [2, 1, 4, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_7 : (((chunkList 10 62 [2, 1, 4, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_8 : (((chunkList 10 62 [2, 1, 4, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_9 : (((chunkList 10 62 [2, 1, 4, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_10 : (((chunkList 10 62 [2, 1, 4, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_11 : (((chunkList 10 62 [2, 1, 4, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_12 : (((chunkList 10 62 [2, 1, 4, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_13 : (((chunkList 10 62 [2, 1, 4, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_14 : (((chunkList 10 62 [2, 1, 4, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753_15 : (((chunkList 10 62 [2, 1, 4, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_753 : (((permsInBallAux 4 0 62 (List.range 10)).drop 753).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 753).take 1 = [[2, 1, 4, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 16 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_753_0
    · exact ball11_pre_753_1
    · exact ball11_pre_753_2
    · exact ball11_pre_753_3
    · exact ball11_pre_753_4
    · exact ball11_pre_753_5
    · exact ball11_pre_753_6
    · exact ball11_pre_753_7
    · exact ball11_pre_753_8
    · exact ball11_pre_753_9
    · exact ball11_pre_753_10
    · exact ball11_pre_753_11
    · exact ball11_pre_753_12
    · exact ball11_pre_753_13
    · exact ball11_pre_753_14
    · exact ball11_pre_753_15
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_757 : (((permsInBallAux 4 0 62 (List.range 10)).drop 757).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_0 : (((chunkList 10 62 [2, 3, 1, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_1 : (((chunkList 10 62 [2, 3, 1, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_2 : (((chunkList 10 62 [2, 3, 1, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_3 : (((chunkList 10 62 [2, 3, 1, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_4 : (((chunkList 10 62 [2, 3, 1, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_5 : (((chunkList 10 62 [2, 3, 1, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_6 : (((chunkList 10 62 [2, 3, 1, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_7 : (((chunkList 10 62 [2, 3, 1, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_8 : (((chunkList 10 62 [2, 3, 1, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_9 : (((chunkList 10 62 [2, 3, 1, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_10 : (((chunkList 10 62 [2, 3, 1, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_11 : (((chunkList 10 62 [2, 3, 1, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_12 : (((chunkList 10 62 [2, 3, 1, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_13 : (((chunkList 10 62 [2, 3, 1, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_14 : (((chunkList 10 62 [2, 3, 1, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_15 : (((chunkList 10 62 [2, 3, 1, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_16 : (((chunkList 10 62 [2, 3, 1, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_17 : (((chunkList 10 62 [2, 3, 1, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798_18 : (((chunkList 10 62 [2, 3, 1, 5]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_798 : (((permsInBallAux 4 0 62 (List.range 10)).drop 798).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 798).take 1 = [[2, 3, 1, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 19 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_798_0
    · exact ball11_pre_798_1
    · exact ball11_pre_798_2
    · exact ball11_pre_798_3
    · exact ball11_pre_798_4
    · exact ball11_pre_798_5
    · exact ball11_pre_798_6
    · exact ball11_pre_798_7
    · exact ball11_pre_798_8
    · exact ball11_pre_798_9
    · exact ball11_pre_798_10
    · exact ball11_pre_798_11
    · exact ball11_pre_798_12
    · exact ball11_pre_798_13
    · exact ball11_pre_798_14
    · exact ball11_pre_798_15
    · exact ball11_pre_798_16
    · exact ball11_pre_798_17
    · exact ball11_pre_798_18
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_807 : (((permsInBallAux 4 0 62 (List.range 10)).drop 807).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_819 : (((permsInBallAux 4 0 62 (List.range 10)).drop 819).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_821 : (((permsInBallAux 4 0 62 (List.range 10)).drop 821).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_866 : (((permsInBallAux 4 0 62 (List.range 10)).drop 866).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_910 : (((permsInBallAux 4 0 62 (List.range 10)).drop 910).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_947 : (((permsInBallAux 4 0 62 (List.range 10)).drop 947).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_977 : (((permsInBallAux 4 0 62 (List.range 10)).drop 977).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1001 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1001).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1015 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1015).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1026_0 : (((chunkList 10 62 [3, 0, 5, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1026_1 : (((chunkList 10 62 [3, 0, 5, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1026_2 : (((chunkList 10 62 [3, 0, 5, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1026_3 : (((chunkList 10 62 [3, 0, 5, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1026 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1026).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1026).take 1 = [[3, 0, 5, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1026_0
    · exact ball11_pre_1026_1
    · exact ball11_pre_1026_2
    · exact ball11_pre_1026_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_0 : (((chunkList 10 62 [3, 0, 7, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_1 : (((chunkList 10 62 [3, 0, 7, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_2 : (((chunkList 10 62 [3, 0, 7, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_3 : (((chunkList 10 62 [3, 0, 7, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_4 : (((chunkList 10 62 [3, 0, 7, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_5 : (((chunkList 10 62 [3, 0, 7, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_6 : (((chunkList 10 62 [3, 0, 7, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037_7 : (((chunkList 10 62 [3, 0, 7, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1037 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1037).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1037).take 1 = [[3, 0, 7, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1037_0
    · exact ball11_pre_1037_1
    · exact ball11_pre_1037_2
    · exact ball11_pre_1037_3
    · exact ball11_pre_1037_4
    · exact ball11_pre_1037_5
    · exact ball11_pre_1037_6
    · exact ball11_pre_1037_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1089 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1089).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_0 : (((chunkList 10 62 [3, 2, 1, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_1 : (((chunkList 10 62 [3, 2, 1, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_2 : (((chunkList 10 62 [3, 2, 1, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_3 : (((chunkList 10 62 [3, 2, 1, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_4 : (((chunkList 10 62 [3, 2, 1, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_5 : (((chunkList 10 62 [3, 2, 1, 6]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_6 : (((chunkList 10 62 [3, 2, 1, 6]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_7 : (((chunkList 10 62 [3, 2, 1, 6]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_8 : (((chunkList 10 62 [3, 2, 1, 6]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_9 : (((chunkList 10 62 [3, 2, 1, 6]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_10 : (((chunkList 10 62 [3, 2, 1, 6]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111_11 : (((chunkList 10 62 [3, 2, 1, 6]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1111 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1111).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1111).take 1 = [[3, 2, 1, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 12 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1111_0
    · exact ball11_pre_1111_1
    · exact ball11_pre_1111_2
    · exact ball11_pre_1111_3
    · exact ball11_pre_1111_4
    · exact ball11_pre_1111_5
    · exact ball11_pre_1111_6
    · exact ball11_pre_1111_7
    · exact ball11_pre_1111_8
    · exact ball11_pre_1111_9
    · exact ball11_pre_1111_10
    · exact ball11_pre_1111_11
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1138 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1138).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1180 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1180).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_0 : (((chunkList 10 62 [3, 5, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_1 : (((chunkList 10 62 [3, 5, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_2 : (((chunkList 10 62 [3, 5, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_3 : (((chunkList 10 62 [3, 5, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_4 : (((chunkList 10 62 [3, 5, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_5 : (((chunkList 10 62 [3, 5, 1, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_6 : (((chunkList 10 62 [3, 5, 1, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_7 : (((chunkList 10 62 [3, 5, 1, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_8 : (((chunkList 10 62 [3, 5, 1, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_9 : (((chunkList 10 62 [3, 5, 1, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_10 : (((chunkList 10 62 [3, 5, 1, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_11 : (((chunkList 10 62 [3, 5, 1, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_12 : (((chunkList 10 62 [3, 5, 1, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196_13 : (((chunkList 10 62 [3, 5, 1, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1196 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1196).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1196).take 1 = [[3, 5, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 14 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1196_0
    · exact ball11_pre_1196_1
    · exact ball11_pre_1196_2
    · exact ball11_pre_1196_3
    · exact ball11_pre_1196_4
    · exact ball11_pre_1196_5
    · exact ball11_pre_1196_6
    · exact ball11_pre_1196_7
    · exact ball11_pre_1196_8
    · exact ball11_pre_1196_9
    · exact ball11_pre_1196_10
    · exact ball11_pre_1196_11
    · exact ball11_pre_1196_12
    · exact ball11_pre_1196_13
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1217 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1217).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1249 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1249).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1276 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1276).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1327 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1327).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_0 : (((chunkList 10 62 [4, 1, 5, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_1 : (((chunkList 10 62 [4, 1, 5, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_2 : (((chunkList 10 62 [4, 1, 5, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_3 : (((chunkList 10 62 [4, 1, 5, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_4 : (((chunkList 10 62 [4, 1, 5, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353_5 : (((chunkList 10 62 [4, 1, 5, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1353 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1353).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1353).take 1 = [[4, 1, 5, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1353_0
    · exact ball11_pre_1353_1
    · exact ball11_pre_1353_2
    · exact ball11_pre_1353_3
    · exact ball11_pre_1353_4
    · exact ball11_pre_1353_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1374 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1374).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1380 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1380).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1418 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1418).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1429_0 : (((chunkList 10 62 [4, 3, 1, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1429_1 : (((chunkList 10 62 [4, 3, 1, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1429 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1429).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1429).take 1 = [[4, 3, 1, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1429_0
    · exact ball11_pre_1429_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1440_0 : (((chunkList 10 62 [4, 3, 5, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1440_1 : (((chunkList 10 62 [4, 3, 5, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1440 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1440).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1440).take 1 = [[4, 3, 5, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1440_0
    · exact ball11_pre_1440_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1458 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1458).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1494 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1494).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1519 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1519).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1560 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1560).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1602 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1602).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_0 : (((chunkList 10 62 [5, 2, 3, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_1 : (((chunkList 10 62 [5, 2, 3, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_2 : (((chunkList 10 62 [5, 2, 3, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_3 : (((chunkList 10 62 [5, 2, 3, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_4 : (((chunkList 10 62 [5, 2, 3, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624_5 : (((chunkList 10 62 [5, 2, 3, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1624 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1624).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1624).take 1 = [[5, 2, 3, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1624_0
    · exact ball11_pre_1624_1
    · exact ball11_pre_1624_2
    · exact ball11_pre_1624_3
    · exact ball11_pre_1624_4
    · exact ball11_pre_1624_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1640 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1640).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1675 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1675).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1708 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1708).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1736_0 : (((chunkList 10 62 [6, 0, 2, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1736_1 : (((chunkList 10 62 [6, 0, 2, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1736_2 : (((chunkList 10 62 [6, 0, 2, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1736 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1736).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1736).take 1 = [[6, 0, 2, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1736_0
    · exact ball11_pre_1736_1
    · exact ball11_pre_1736_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_0 : (((chunkList 10 62 [6, 0, 3, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_1 : (((chunkList 10 62 [6, 0, 3, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_2 : (((chunkList 10 62 [6, 0, 3, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_3 : (((chunkList 10 62 [6, 0, 3, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_4 : (((chunkList 10 62 [6, 0, 3, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_5 : (((chunkList 10 62 [6, 0, 3, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740_6 : (((chunkList 10 62 [6, 0, 3, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1740 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1740).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1740).take 1 = [[6, 0, 3, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 7 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1740_0
    · exact ball11_pre_1740_1
    · exact ball11_pre_1740_2
    · exact ball11_pre_1740_3
    · exact ball11_pre_1740_4
    · exact ball11_pre_1740_5
    · exact ball11_pre_1740_6
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1743 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1743).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1747 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1747).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1782 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1782).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1819 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1819).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1846 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1846).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1870 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1870).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1902 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1902).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1928 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1928).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1952 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1952).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

end ToeplitzPerm
