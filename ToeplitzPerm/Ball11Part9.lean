import ToeplitzPerm.SmallCasesExt11

/-! In-kernel Ryser checks for `n = 11` (Δ-ball `2Δ ≤ 62`, length-4 prefixes, file 9 of 24).
Chunks with more than 8 permutations are split into sub-blocks. Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_0 : (((chunkList 10 62 [0, 1, 2, 9]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_1 : (((chunkList 10 62 [0, 1, 2, 9]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_2 : (((chunkList 10 62 [0, 1, 2, 9]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_3 : (((chunkList 10 62 [0, 1, 2, 9]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_4 : (((chunkList 10 62 [0, 1, 2, 9]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_5 : (((chunkList 10 62 [0, 1, 2, 9]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_6 : (((chunkList 10 62 [0, 1, 2, 9]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_7 : (((chunkList 10 62 [0, 1, 2, 9]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_8 : (((chunkList 10 62 [0, 1, 2, 9]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_9 : (((chunkList 10 62 [0, 1, 2, 9]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_10 : (((chunkList 10 62 [0, 1, 2, 9]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_11 : (((chunkList 10 62 [0, 1, 2, 9]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_12 : (((chunkList 10 62 [0, 1, 2, 9]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_13 : (((chunkList 10 62 [0, 1, 2, 9]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_14 : (((chunkList 10 62 [0, 1, 2, 9]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_15 : (((chunkList 10 62 [0, 1, 2, 9]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_16 : (((chunkList 10 62 [0, 1, 2, 9]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_17 : (((chunkList 10 62 [0, 1, 2, 9]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6_18 : (((chunkList 10 62 [0, 1, 2, 9]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_6 : (((permsInBallAux 4 0 62 (List.range 10)).drop 6).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 6).take 1 = [[0, 1, 2, 9]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 19 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_6_0
    · exact ball11_pre_6_1
    · exact ball11_pre_6_2
    · exact ball11_pre_6_3
    · exact ball11_pre_6_4
    · exact ball11_pre_6_5
    · exact ball11_pre_6_6
    · exact ball11_pre_6_7
    · exact ball11_pre_6_8
    · exact ball11_pre_6_9
    · exact ball11_pre_6_10
    · exact ball11_pre_6_11
    · exact ball11_pre_6_12
    · exact ball11_pre_6_13
    · exact ball11_pre_6_14
    · exact ball11_pre_6_15
    · exact ball11_pre_6_16
    · exact ball11_pre_6_17
    · exact ball11_pre_6_18
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_0 : (((chunkList 10 62 [0, 1, 6, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_1 : (((chunkList 10 62 [0, 1, 6, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_2 : (((chunkList 10 62 [0, 1, 6, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_3 : (((chunkList 10 62 [0, 1, 6, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_4 : (((chunkList 10 62 [0, 1, 6, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_5 : (((chunkList 10 62 [0, 1, 6, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_6 : (((chunkList 10 62 [0, 1, 6, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_7 : (((chunkList 10 62 [0, 1, 6, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_8 : (((chunkList 10 62 [0, 1, 6, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_9 : (((chunkList 10 62 [0, 1, 6, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_10 : (((chunkList 10 62 [0, 1, 6, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_11 : (((chunkList 10 62 [0, 1, 6, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_12 : (((chunkList 10 62 [0, 1, 6, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_13 : (((chunkList 10 62 [0, 1, 6, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_14 : (((chunkList 10 62 [0, 1, 6, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_15 : (((chunkList 10 62 [0, 1, 6, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_16 : (((chunkList 10 62 [0, 1, 6, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_17 : (((chunkList 10 62 [0, 1, 6, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_18 : (((chunkList 10 62 [0, 1, 6, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_19 : (((chunkList 10 62 [0, 1, 6, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_20 : (((chunkList 10 62 [0, 1, 6, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_21 : (((chunkList 10 62 [0, 1, 6, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_22 : (((chunkList 10 62 [0, 1, 6, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_23 : (((chunkList 10 62 [0, 1, 6, 2]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_24 : (((chunkList 10 62 [0, 1, 6, 2]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_25 : (((chunkList 10 62 [0, 1, 6, 2]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_26 : (((chunkList 10 62 [0, 1, 6, 2]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_27 : (((chunkList 10 62 [0, 1, 6, 2]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_28 : (((chunkList 10 62 [0, 1, 6, 2]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_29 : (((chunkList 10 62 [0, 1, 6, 2]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_30 : (((chunkList 10 62 [0, 1, 6, 2]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_31 : (((chunkList 10 62 [0, 1, 6, 2]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_32 : (((chunkList 10 62 [0, 1, 6, 2]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_33 : (((chunkList 10 62 [0, 1, 6, 2]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_34 : (((chunkList 10 62 [0, 1, 6, 2]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_35 : (((chunkList 10 62 [0, 1, 6, 2]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_36 : (((chunkList 10 62 [0, 1, 6, 2]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_37 : (((chunkList 10 62 [0, 1, 6, 2]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_38 : (((chunkList 10 62 [0, 1, 6, 2]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_39 : (((chunkList 10 62 [0, 1, 6, 2]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_40 : (((chunkList 10 62 [0, 1, 6, 2]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_41 : (((chunkList 10 62 [0, 1, 6, 2]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28_42 : (((chunkList 10 62 [0, 1, 6, 2]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_28 : (((permsInBallAux 4 0 62 (List.range 10)).drop 28).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 28).take 1 = [[0, 1, 6, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 43 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_28_0
    · exact ball11_pre_28_1
    · exact ball11_pre_28_2
    · exact ball11_pre_28_3
    · exact ball11_pre_28_4
    · exact ball11_pre_28_5
    · exact ball11_pre_28_6
    · exact ball11_pre_28_7
    · exact ball11_pre_28_8
    · exact ball11_pre_28_9
    · exact ball11_pre_28_10
    · exact ball11_pre_28_11
    · exact ball11_pre_28_12
    · exact ball11_pre_28_13
    · exact ball11_pre_28_14
    · exact ball11_pre_28_15
    · exact ball11_pre_28_16
    · exact ball11_pre_28_17
    · exact ball11_pre_28_18
    · exact ball11_pre_28_19
    · exact ball11_pre_28_20
    · exact ball11_pre_28_21
    · exact ball11_pre_28_22
    · exact ball11_pre_28_23
    · exact ball11_pre_28_24
    · exact ball11_pre_28_25
    · exact ball11_pre_28_26
    · exact ball11_pre_28_27
    · exact ball11_pre_28_28
    · exact ball11_pre_28_29
    · exact ball11_pre_28_30
    · exact ball11_pre_28_31
    · exact ball11_pre_28_32
    · exact ball11_pre_28_33
    · exact ball11_pre_28_34
    · exact ball11_pre_28_35
    · exact ball11_pre_28_36
    · exact ball11_pre_28_37
    · exact ball11_pre_28_38
    · exact ball11_pre_28_39
    · exact ball11_pre_28_40
    · exact ball11_pre_28_41
    · exact ball11_pre_28_42
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39_0 : (((chunkList 10 62 [0, 1, 7, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39_1 : (((chunkList 10 62 [0, 1, 7, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39_2 : (((chunkList 10 62 [0, 1, 7, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39_3 : (((chunkList 10 62 [0, 1, 7, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39_4 : (((chunkList 10 62 [0, 1, 7, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_39 : (((permsInBallAux 4 0 62 (List.range 10)).drop 39).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 39).take 1 = [[0, 1, 7, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_39_0
    · exact ball11_pre_39_1
    · exact ball11_pre_39_2
    · exact ball11_pre_39_3
    · exact ball11_pre_39_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_100 : (((permsInBallAux 4 0 62 (List.range 10)).drop 100).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_0 : (((chunkList 10 62 [0, 3, 2, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_1 : (((chunkList 10 62 [0, 3, 2, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_2 : (((chunkList 10 62 [0, 3, 2, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_3 : (((chunkList 10 62 [0, 3, 2, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_4 : (((chunkList 10 62 [0, 3, 2, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_5 : (((chunkList 10 62 [0, 3, 2, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_6 : (((chunkList 10 62 [0, 3, 2, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_7 : (((chunkList 10 62 [0, 3, 2, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_8 : (((chunkList 10 62 [0, 3, 2, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_9 : (((chunkList 10 62 [0, 3, 2, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_10 : (((chunkList 10 62 [0, 3, 2, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_11 : (((chunkList 10 62 [0, 3, 2, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_12 : (((chunkList 10 62 [0, 3, 2, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_13 : (((chunkList 10 62 [0, 3, 2, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_14 : (((chunkList 10 62 [0, 3, 2, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_15 : (((chunkList 10 62 [0, 3, 2, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_16 : (((chunkList 10 62 [0, 3, 2, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_17 : (((chunkList 10 62 [0, 3, 2, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_18 : (((chunkList 10 62 [0, 3, 2, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_19 : (((chunkList 10 62 [0, 3, 2, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_20 : (((chunkList 10 62 [0, 3, 2, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_21 : (((chunkList 10 62 [0, 3, 2, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_22 : (((chunkList 10 62 [0, 3, 2, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_23 : (((chunkList 10 62 [0, 3, 2, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_24 : (((chunkList 10 62 [0, 3, 2, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_25 : (((chunkList 10 62 [0, 3, 2, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_26 : (((chunkList 10 62 [0, 3, 2, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_27 : (((chunkList 10 62 [0, 3, 2, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_28 : (((chunkList 10 62 [0, 3, 2, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_29 : (((chunkList 10 62 [0, 3, 2, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_30 : (((chunkList 10 62 [0, 3, 2, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_31 : (((chunkList 10 62 [0, 3, 2, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_32 : (((chunkList 10 62 [0, 3, 2, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_33 : (((chunkList 10 62 [0, 3, 2, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_34 : (((chunkList 10 62 [0, 3, 2, 1]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_35 : (((chunkList 10 62 [0, 3, 2, 1]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_36 : (((chunkList 10 62 [0, 3, 2, 1]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_37 : (((chunkList 10 62 [0, 3, 2, 1]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_38 : (((chunkList 10 62 [0, 3, 2, 1]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_39 : (((chunkList 10 62 [0, 3, 2, 1]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_40 : (((chunkList 10 62 [0, 3, 2, 1]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_41 : (((chunkList 10 62 [0, 3, 2, 1]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_42 : (((chunkList 10 62 [0, 3, 2, 1]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_43 : (((chunkList 10 62 [0, 3, 2, 1]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_44 : (((chunkList 10 62 [0, 3, 2, 1]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_45 : (((chunkList 10 62 [0, 3, 2, 1]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_46 : (((chunkList 10 62 [0, 3, 2, 1]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_47 : (((chunkList 10 62 [0, 3, 2, 1]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_48 : (((chunkList 10 62 [0, 3, 2, 1]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_49 : (((chunkList 10 62 [0, 3, 2, 1]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_50 : (((chunkList 10 62 [0, 3, 2, 1]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_51 : (((chunkList 10 62 [0, 3, 2, 1]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_52 : (((chunkList 10 62 [0, 3, 2, 1]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_53 : (((chunkList 10 62 [0, 3, 2, 1]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_54 : (((chunkList 10 62 [0, 3, 2, 1]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_55 : (((chunkList 10 62 [0, 3, 2, 1]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_56 : (((chunkList 10 62 [0, 3, 2, 1]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_57 : (((chunkList 10 62 [0, 3, 2, 1]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_58 : (((chunkList 10 62 [0, 3, 2, 1]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_59 : (((chunkList 10 62 [0, 3, 2, 1]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_60 : (((chunkList 10 62 [0, 3, 2, 1]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_61 : (((chunkList 10 62 [0, 3, 2, 1]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_62 : (((chunkList 10 62 [0, 3, 2, 1]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_63 : (((chunkList 10 62 [0, 3, 2, 1]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_64 : (((chunkList 10 62 [0, 3, 2, 1]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_65 : (((chunkList 10 62 [0, 3, 2, 1]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_66 : (((chunkList 10 62 [0, 3, 2, 1]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_67 : (((chunkList 10 62 [0, 3, 2, 1]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_68 : (((chunkList 10 62 [0, 3, 2, 1]).drop (68 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_69 : (((chunkList 10 62 [0, 3, 2, 1]).drop (69 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_70 : (((chunkList 10 62 [0, 3, 2, 1]).drop (70 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_71 : (((chunkList 10 62 [0, 3, 2, 1]).drop (71 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_72 : (((chunkList 10 62 [0, 3, 2, 1]).drop (72 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_73 : (((chunkList 10 62 [0, 3, 2, 1]).drop (73 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_74 : (((chunkList 10 62 [0, 3, 2, 1]).drop (74 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_75 : (((chunkList 10 62 [0, 3, 2, 1]).drop (75 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_76 : (((chunkList 10 62 [0, 3, 2, 1]).drop (76 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_77 : (((chunkList 10 62 [0, 3, 2, 1]).drop (77 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_78 : (((chunkList 10 62 [0, 3, 2, 1]).drop (78 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113_79 : (((chunkList 10 62 [0, 3, 2, 1]).drop (79 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_113 : (((permsInBallAux 4 0 62 (List.range 10)).drop 113).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 113).take 1 = [[0, 3, 2, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 80 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_113_0
    · exact ball11_pre_113_1
    · exact ball11_pre_113_2
    · exact ball11_pre_113_3
    · exact ball11_pre_113_4
    · exact ball11_pre_113_5
    · exact ball11_pre_113_6
    · exact ball11_pre_113_7
    · exact ball11_pre_113_8
    · exact ball11_pre_113_9
    · exact ball11_pre_113_10
    · exact ball11_pre_113_11
    · exact ball11_pre_113_12
    · exact ball11_pre_113_13
    · exact ball11_pre_113_14
    · exact ball11_pre_113_15
    · exact ball11_pre_113_16
    · exact ball11_pre_113_17
    · exact ball11_pre_113_18
    · exact ball11_pre_113_19
    · exact ball11_pre_113_20
    · exact ball11_pre_113_21
    · exact ball11_pre_113_22
    · exact ball11_pre_113_23
    · exact ball11_pre_113_24
    · exact ball11_pre_113_25
    · exact ball11_pre_113_26
    · exact ball11_pre_113_27
    · exact ball11_pre_113_28
    · exact ball11_pre_113_29
    · exact ball11_pre_113_30
    · exact ball11_pre_113_31
    · exact ball11_pre_113_32
    · exact ball11_pre_113_33
    · exact ball11_pre_113_34
    · exact ball11_pre_113_35
    · exact ball11_pre_113_36
    · exact ball11_pre_113_37
    · exact ball11_pre_113_38
    · exact ball11_pre_113_39
    · exact ball11_pre_113_40
    · exact ball11_pre_113_41
    · exact ball11_pre_113_42
    · exact ball11_pre_113_43
    · exact ball11_pre_113_44
    · exact ball11_pre_113_45
    · exact ball11_pre_113_46
    · exact ball11_pre_113_47
    · exact ball11_pre_113_48
    · exact ball11_pre_113_49
    · exact ball11_pre_113_50
    · exact ball11_pre_113_51
    · exact ball11_pre_113_52
    · exact ball11_pre_113_53
    · exact ball11_pre_113_54
    · exact ball11_pre_113_55
    · exact ball11_pre_113_56
    · exact ball11_pre_113_57
    · exact ball11_pre_113_58
    · exact ball11_pre_113_59
    · exact ball11_pre_113_60
    · exact ball11_pre_113_61
    · exact ball11_pre_113_62
    · exact ball11_pre_113_63
    · exact ball11_pre_113_64
    · exact ball11_pre_113_65
    · exact ball11_pre_113_66
    · exact ball11_pre_113_67
    · exact ball11_pre_113_68
    · exact ball11_pre_113_69
    · exact ball11_pre_113_70
    · exact ball11_pre_113_71
    · exact ball11_pre_113_72
    · exact ball11_pre_113_73
    · exact ball11_pre_113_74
    · exact ball11_pre_113_75
    · exact ball11_pre_113_76
    · exact ball11_pre_113_77
    · exact ball11_pre_113_78
    · exact ball11_pre_113_79
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_0 : (((chunkList 10 62 [0, 3, 5, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_1 : (((chunkList 10 62 [0, 3, 5, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_2 : (((chunkList 10 62 [0, 3, 5, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_3 : (((chunkList 10 62 [0, 3, 5, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_4 : (((chunkList 10 62 [0, 3, 5, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_5 : (((chunkList 10 62 [0, 3, 5, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_6 : (((chunkList 10 62 [0, 3, 5, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_7 : (((chunkList 10 62 [0, 3, 5, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_8 : (((chunkList 10 62 [0, 3, 5, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_9 : (((chunkList 10 62 [0, 3, 5, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_10 : (((chunkList 10 62 [0, 3, 5, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_11 : (((chunkList 10 62 [0, 3, 5, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_12 : (((chunkList 10 62 [0, 3, 5, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_13 : (((chunkList 10 62 [0, 3, 5, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_14 : (((chunkList 10 62 [0, 3, 5, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129_15 : (((chunkList 10 62 [0, 3, 5, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_129 : (((permsInBallAux 4 0 62 (List.range 10)).drop 129).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 129).take 1 = [[0, 3, 5, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 16 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_129_0
    · exact ball11_pre_129_1
    · exact ball11_pre_129_2
    · exact ball11_pre_129_3
    · exact ball11_pre_129_4
    · exact ball11_pre_129_5
    · exact ball11_pre_129_6
    · exact ball11_pre_129_7
    · exact ball11_pre_129_8
    · exact ball11_pre_129_9
    · exact ball11_pre_129_10
    · exact ball11_pre_129_11
    · exact ball11_pre_129_12
    · exact ball11_pre_129_13
    · exact ball11_pre_129_14
    · exact ball11_pre_129_15
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_131_0 : (((chunkList 10 62 [0, 3, 5, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_131_1 : (((chunkList 10 62 [0, 3, 5, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_131_2 : (((chunkList 10 62 [0, 3, 5, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_131 : (((permsInBallAux 4 0 62 (List.range 10)).drop 131).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 131).take 1 = [[0, 3, 5, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_131_0
    · exact ball11_pre_131_1
    · exact ball11_pre_131_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_0 : (((chunkList 10 62 [0, 3, 6, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_1 : (((chunkList 10 62 [0, 3, 6, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_2 : (((chunkList 10 62 [0, 3, 6, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_3 : (((chunkList 10 62 [0, 3, 6, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_4 : (((chunkList 10 62 [0, 3, 6, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137_5 : (((chunkList 10 62 [0, 3, 6, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_137 : (((permsInBallAux 4 0 62 (List.range 10)).drop 137).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 137).take 1 = [[0, 3, 6, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_137_0
    · exact ball11_pre_137_1
    · exact ball11_pre_137_2
    · exact ball11_pre_137_3
    · exact ball11_pre_137_4
    · exact ball11_pre_137_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_192 : (((permsInBallAux 4 0 62 (List.range 10)).drop 192).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_244 : (((permsInBallAux 4 0 62 (List.range 10)).drop 244).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_248 : (((permsInBallAux 4 0 62 (List.range 10)).drop 248).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_0 : (((chunkList 10 62 [0, 6, 3, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_1 : (((chunkList 10 62 [0, 6, 3, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_2 : (((chunkList 10 62 [0, 6, 3, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_3 : (((chunkList 10 62 [0, 6, 3, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_4 : (((chunkList 10 62 [0, 6, 3, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_5 : (((chunkList 10 62 [0, 6, 3, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_6 : (((chunkList 10 62 [0, 6, 3, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_7 : (((chunkList 10 62 [0, 6, 3, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_8 : (((chunkList 10 62 [0, 6, 3, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_9 : (((chunkList 10 62 [0, 6, 3, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_10 : (((chunkList 10 62 [0, 6, 3, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_11 : (((chunkList 10 62 [0, 6, 3, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268_12 : (((chunkList 10 62 [0, 6, 3, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_268 : (((permsInBallAux 4 0 62 (List.range 10)).drop 268).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 268).take 1 = [[0, 6, 3, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 13 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_268_0
    · exact ball11_pre_268_1
    · exact ball11_pre_268_2
    · exact ball11_pre_268_3
    · exact ball11_pre_268_4
    · exact ball11_pre_268_5
    · exact ball11_pre_268_6
    · exact ball11_pre_268_7
    · exact ball11_pre_268_8
    · exact ball11_pre_268_9
    · exact ball11_pre_268_10
    · exact ball11_pre_268_11
    · exact ball11_pre_268_12
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_299 : (((permsInBallAux 4 0 62 (List.range 10)).drop 299).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_0 : (((chunkList 10 62 [0, 7, 3, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_1 : (((chunkList 10 62 [0, 7, 3, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_2 : (((chunkList 10 62 [0, 7, 3, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_3 : (((chunkList 10 62 [0, 7, 3, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_4 : (((chunkList 10 62 [0, 7, 3, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306_5 : (((chunkList 10 62 [0, 7, 3, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_306 : (((permsInBallAux 4 0 62 (List.range 10)).drop 306).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 306).take 1 = [[0, 7, 3, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_306_0
    · exact ball11_pre_306_1
    · exact ball11_pre_306_2
    · exact ball11_pre_306_3
    · exact ball11_pre_306_4
    · exact ball11_pre_306_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_340 : (((permsInBallAux 4 0 62 (List.range 10)).drop 340).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377_0 : (((chunkList 10 62 [1, 0, 5, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377_1 : (((chunkList 10 62 [1, 0, 5, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377_2 : (((chunkList 10 62 [1, 0, 5, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377_3 : (((chunkList 10 62 [1, 0, 5, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377_4 : (((chunkList 10 62 [1, 0, 5, 8]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_377 : (((permsInBallAux 4 0 62 (List.range 10)).drop 377).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 377).take 1 = [[1, 0, 5, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_377_0
    · exact ball11_pre_377_1
    · exact ball11_pre_377_2
    · exact ball11_pre_377_3
    · exact ball11_pre_377_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_0 : (((chunkList 10 62 [1, 2, 0, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_1 : (((chunkList 10 62 [1, 2, 0, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_2 : (((chunkList 10 62 [1, 2, 0, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_3 : (((chunkList 10 62 [1, 2, 0, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_4 : (((chunkList 10 62 [1, 2, 0, 8]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_5 : (((chunkList 10 62 [1, 2, 0, 8]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_6 : (((chunkList 10 62 [1, 2, 0, 8]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_7 : (((chunkList 10 62 [1, 2, 0, 8]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_8 : (((chunkList 10 62 [1, 2, 0, 8]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_9 : (((chunkList 10 62 [1, 2, 0, 8]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_10 : (((chunkList 10 62 [1, 2, 0, 8]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_11 : (((chunkList 10 62 [1, 2, 0, 8]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_12 : (((chunkList 10 62 [1, 2, 0, 8]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_13 : (((chunkList 10 62 [1, 2, 0, 8]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_14 : (((chunkList 10 62 [1, 2, 0, 8]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_15 : (((chunkList 10 62 [1, 2, 0, 8]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_16 : (((chunkList 10 62 [1, 2, 0, 8]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_17 : (((chunkList 10 62 [1, 2, 0, 8]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_18 : (((chunkList 10 62 [1, 2, 0, 8]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_19 : (((chunkList 10 62 [1, 2, 0, 8]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_20 : (((chunkList 10 62 [1, 2, 0, 8]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_21 : (((chunkList 10 62 [1, 2, 0, 8]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_22 : (((chunkList 10 62 [1, 2, 0, 8]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_23 : (((chunkList 10 62 [1, 2, 0, 8]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408_24 : (((chunkList 10 62 [1, 2, 0, 8]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_408 : (((permsInBallAux 4 0 62 (List.range 10)).drop 408).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 408).take 1 = [[1, 2, 0, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 25 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_408_0
    · exact ball11_pre_408_1
    · exact ball11_pre_408_2
    · exact ball11_pre_408_3
    · exact ball11_pre_408_4
    · exact ball11_pre_408_5
    · exact ball11_pre_408_6
    · exact ball11_pre_408_7
    · exact ball11_pre_408_8
    · exact ball11_pre_408_9
    · exact ball11_pre_408_10
    · exact ball11_pre_408_11
    · exact ball11_pre_408_12
    · exact ball11_pre_408_13
    · exact ball11_pre_408_14
    · exact ball11_pre_408_15
    · exact ball11_pre_408_16
    · exact ball11_pre_408_17
    · exact ball11_pre_408_18
    · exact ball11_pre_408_19
    · exact ball11_pre_408_20
    · exact ball11_pre_408_21
    · exact ball11_pre_408_22
    · exact ball11_pre_408_23
    · exact ball11_pre_408_24
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_0 : (((chunkList 10 62 [1, 2, 4, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_1 : (((chunkList 10 62 [1, 2, 4, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_2 : (((chunkList 10 62 [1, 2, 4, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_3 : (((chunkList 10 62 [1, 2, 4, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_4 : (((chunkList 10 62 [1, 2, 4, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_5 : (((chunkList 10 62 [1, 2, 4, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_6 : (((chunkList 10 62 [1, 2, 4, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_7 : (((chunkList 10 62 [1, 2, 4, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_8 : (((chunkList 10 62 [1, 2, 4, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_9 : (((chunkList 10 62 [1, 2, 4, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_10 : (((chunkList 10 62 [1, 2, 4, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_11 : (((chunkList 10 62 [1, 2, 4, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_12 : (((chunkList 10 62 [1, 2, 4, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_13 : (((chunkList 10 62 [1, 2, 4, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_14 : (((chunkList 10 62 [1, 2, 4, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_15 : (((chunkList 10 62 [1, 2, 4, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_16 : (((chunkList 10 62 [1, 2, 4, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419_17 : (((chunkList 10 62 [1, 2, 4, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_419 : (((permsInBallAux 4 0 62 (List.range 10)).drop 419).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 419).take 1 = [[1, 2, 4, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 18 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_419_0
    · exact ball11_pre_419_1
    · exact ball11_pre_419_2
    · exact ball11_pre_419_3
    · exact ball11_pre_419_4
    · exact ball11_pre_419_5
    · exact ball11_pre_419_6
    · exact ball11_pre_419_7
    · exact ball11_pre_419_8
    · exact ball11_pre_419_9
    · exact ball11_pre_419_10
    · exact ball11_pre_419_11
    · exact ball11_pre_419_12
    · exact ball11_pre_419_13
    · exact ball11_pre_419_14
    · exact ball11_pre_419_15
    · exact ball11_pre_419_16
    · exact ball11_pre_419_17
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_447 : (((permsInBallAux 4 0 62 (List.range 10)).drop 447).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_461_0 : (((chunkList 10 62 [1, 3, 0, 9]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_461_1 : (((chunkList 10 62 [1, 3, 0, 9]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_461_2 : (((chunkList 10 62 [1, 3, 0, 9]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_461_3 : (((chunkList 10 62 [1, 3, 0, 9]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_461 : (((permsInBallAux 4 0 62 (List.range 10)).drop 461).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 461).take 1 = [[1, 3, 0, 9]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_461_0
    · exact ball11_pre_461_1
    · exact ball11_pre_461_2
    · exact ball11_pre_461_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_0 : (((chunkList 10 62 [1, 4, 2, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_1 : (((chunkList 10 62 [1, 4, 2, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_2 : (((chunkList 10 62 [1, 4, 2, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_3 : (((chunkList 10 62 [1, 4, 2, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_4 : (((chunkList 10 62 [1, 4, 2, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_5 : (((chunkList 10 62 [1, 4, 2, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_6 : (((chunkList 10 62 [1, 4, 2, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_7 : (((chunkList 10 62 [1, 4, 2, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_8 : (((chunkList 10 62 [1, 4, 2, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_9 : (((chunkList 10 62 [1, 4, 2, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_10 : (((chunkList 10 62 [1, 4, 2, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_11 : (((chunkList 10 62 [1, 4, 2, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_12 : (((chunkList 10 62 [1, 4, 2, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_13 : (((chunkList 10 62 [1, 4, 2, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_14 : (((chunkList 10 62 [1, 4, 2, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_15 : (((chunkList 10 62 [1, 4, 2, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_16 : (((chunkList 10 62 [1, 4, 2, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_17 : (((chunkList 10 62 [1, 4, 2, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_18 : (((chunkList 10 62 [1, 4, 2, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_19 : (((chunkList 10 62 [1, 4, 2, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_20 : (((chunkList 10 62 [1, 4, 2, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_21 : (((chunkList 10 62 [1, 4, 2, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_22 : (((chunkList 10 62 [1, 4, 2, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_23 : (((chunkList 10 62 [1, 4, 2, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_24 : (((chunkList 10 62 [1, 4, 2, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_25 : (((chunkList 10 62 [1, 4, 2, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_26 : (((chunkList 10 62 [1, 4, 2, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_27 : (((chunkList 10 62 [1, 4, 2, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_28 : (((chunkList 10 62 [1, 4, 2, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_29 : (((chunkList 10 62 [1, 4, 2, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_30 : (((chunkList 10 62 [1, 4, 2, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_31 : (((chunkList 10 62 [1, 4, 2, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_32 : (((chunkList 10 62 [1, 4, 2, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_33 : (((chunkList 10 62 [1, 4, 2, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_34 : (((chunkList 10 62 [1, 4, 2, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_35 : (((chunkList 10 62 [1, 4, 2, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_36 : (((chunkList 10 62 [1, 4, 2, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_37 : (((chunkList 10 62 [1, 4, 2, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_38 : (((chunkList 10 62 [1, 4, 2, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_39 : (((chunkList 10 62 [1, 4, 2, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_40 : (((chunkList 10 62 [1, 4, 2, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_41 : (((chunkList 10 62 [1, 4, 2, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_42 : (((chunkList 10 62 [1, 4, 2, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_43 : (((chunkList 10 62 [1, 4, 2, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_44 : (((chunkList 10 62 [1, 4, 2, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_45 : (((chunkList 10 62 [1, 4, 2, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_46 : (((chunkList 10 62 [1, 4, 2, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_47 : (((chunkList 10 62 [1, 4, 2, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_48 : (((chunkList 10 62 [1, 4, 2, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_49 : (((chunkList 10 62 [1, 4, 2, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512_50 : (((chunkList 10 62 [1, 4, 2, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_512 : (((permsInBallAux 4 0 62 (List.range 10)).drop 512).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 512).take 1 = [[1, 4, 2, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 51 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_512_0
    · exact ball11_pre_512_1
    · exact ball11_pre_512_2
    · exact ball11_pre_512_3
    · exact ball11_pre_512_4
    · exact ball11_pre_512_5
    · exact ball11_pre_512_6
    · exact ball11_pre_512_7
    · exact ball11_pre_512_8
    · exact ball11_pre_512_9
    · exact ball11_pre_512_10
    · exact ball11_pre_512_11
    · exact ball11_pre_512_12
    · exact ball11_pre_512_13
    · exact ball11_pre_512_14
    · exact ball11_pre_512_15
    · exact ball11_pre_512_16
    · exact ball11_pre_512_17
    · exact ball11_pre_512_18
    · exact ball11_pre_512_19
    · exact ball11_pre_512_20
    · exact ball11_pre_512_21
    · exact ball11_pre_512_22
    · exact ball11_pre_512_23
    · exact ball11_pre_512_24
    · exact ball11_pre_512_25
    · exact ball11_pre_512_26
    · exact ball11_pre_512_27
    · exact ball11_pre_512_28
    · exact ball11_pre_512_29
    · exact ball11_pre_512_30
    · exact ball11_pre_512_31
    · exact ball11_pre_512_32
    · exact ball11_pre_512_33
    · exact ball11_pre_512_34
    · exact ball11_pre_512_35
    · exact ball11_pre_512_36
    · exact ball11_pre_512_37
    · exact ball11_pre_512_38
    · exact ball11_pre_512_39
    · exact ball11_pre_512_40
    · exact ball11_pre_512_41
    · exact ball11_pre_512_42
    · exact ball11_pre_512_43
    · exact ball11_pre_512_44
    · exact ball11_pre_512_45
    · exact ball11_pre_512_46
    · exact ball11_pre_512_47
    · exact ball11_pre_512_48
    · exact ball11_pre_512_49
    · exact ball11_pre_512_50
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_518 : (((permsInBallAux 4 0 62 (List.range 10)).drop 518).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_0 : (((chunkList 10 62 [1, 4, 3, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_1 : (((chunkList 10 62 [1, 4, 3, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_2 : (((chunkList 10 62 [1, 4, 3, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_3 : (((chunkList 10 62 [1, 4, 3, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_4 : (((chunkList 10 62 [1, 4, 3, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_5 : (((chunkList 10 62 [1, 4, 3, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_6 : (((chunkList 10 62 [1, 4, 3, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_7 : (((chunkList 10 62 [1, 4, 3, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_8 : (((chunkList 10 62 [1, 4, 3, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_9 : (((chunkList 10 62 [1, 4, 3, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_10 : (((chunkList 10 62 [1, 4, 3, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_11 : (((chunkList 10 62 [1, 4, 3, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_12 : (((chunkList 10 62 [1, 4, 3, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_13 : (((chunkList 10 62 [1, 4, 3, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_14 : (((chunkList 10 62 [1, 4, 3, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_15 : (((chunkList 10 62 [1, 4, 3, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_16 : (((chunkList 10 62 [1, 4, 3, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_17 : (((chunkList 10 62 [1, 4, 3, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_18 : (((chunkList 10 62 [1, 4, 3, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_19 : (((chunkList 10 62 [1, 4, 3, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_20 : (((chunkList 10 62 [1, 4, 3, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_21 : (((chunkList 10 62 [1, 4, 3, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_22 : (((chunkList 10 62 [1, 4, 3, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_23 : (((chunkList 10 62 [1, 4, 3, 2]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520_24 : (((chunkList 10 62 [1, 4, 3, 2]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_520 : (((permsInBallAux 4 0 62 (List.range 10)).drop 520).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 520).take 1 = [[1, 4, 3, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 25 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_520_0
    · exact ball11_pre_520_1
    · exact ball11_pre_520_2
    · exact ball11_pre_520_3
    · exact ball11_pre_520_4
    · exact ball11_pre_520_5
    · exact ball11_pre_520_6
    · exact ball11_pre_520_7
    · exact ball11_pre_520_8
    · exact ball11_pre_520_9
    · exact ball11_pre_520_10
    · exact ball11_pre_520_11
    · exact ball11_pre_520_12
    · exact ball11_pre_520_13
    · exact ball11_pre_520_14
    · exact ball11_pre_520_15
    · exact ball11_pre_520_16
    · exact ball11_pre_520_17
    · exact ball11_pre_520_18
    · exact ball11_pre_520_19
    · exact ball11_pre_520_20
    · exact ball11_pre_520_21
    · exact ball11_pre_520_22
    · exact ball11_pre_520_23
    · exact ball11_pre_520_24
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534_0 : (((chunkList 10 62 [1, 4, 6, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534_1 : (((chunkList 10 62 [1, 4, 6, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534_2 : (((chunkList 10 62 [1, 4, 6, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534_3 : (((chunkList 10 62 [1, 4, 6, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534_4 : (((chunkList 10 62 [1, 4, 6, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_534 : (((permsInBallAux 4 0 62 (List.range 10)).drop 534).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 534).take 1 = [[1, 4, 6, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_534_0
    · exact ball11_pre_534_1
    · exact ball11_pre_534_2
    · exact ball11_pre_534_3
    · exact ball11_pre_534_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_0 : (((chunkList 10 62 [1, 5, 2, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_1 : (((chunkList 10 62 [1, 5, 2, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_2 : (((chunkList 10 62 [1, 5, 2, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_3 : (((chunkList 10 62 [1, 5, 2, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_4 : (((chunkList 10 62 [1, 5, 2, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_5 : (((chunkList 10 62 [1, 5, 2, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_6 : (((chunkList 10 62 [1, 5, 2, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_7 : (((chunkList 10 62 [1, 5, 2, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_8 : (((chunkList 10 62 [1, 5, 2, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_9 : (((chunkList 10 62 [1, 5, 2, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563_10 : (((chunkList 10 62 [1, 5, 2, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_563 : (((permsInBallAux 4 0 62 (List.range 10)).drop 563).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 563).take 1 = [[1, 5, 2, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_563_0
    · exact ball11_pre_563_1
    · exact ball11_pre_563_2
    · exact ball11_pre_563_3
    · exact ball11_pre_563_4
    · exact ball11_pre_563_5
    · exact ball11_pre_563_6
    · exact ball11_pre_563_7
    · exact ball11_pre_563_8
    · exact ball11_pre_563_9
    · exact ball11_pre_563_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_572 : (((permsInBallAux 4 0 62 (List.range 10)).drop 572).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_0 : (((chunkList 10 62 [1, 5, 4, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_1 : (((chunkList 10 62 [1, 5, 4, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_2 : (((chunkList 10 62 [1, 5, 4, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_3 : (((chunkList 10 62 [1, 5, 4, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_4 : (((chunkList 10 62 [1, 5, 4, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_5 : (((chunkList 10 62 [1, 5, 4, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_6 : (((chunkList 10 62 [1, 5, 4, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_7 : (((chunkList 10 62 [1, 5, 4, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_8 : (((chunkList 10 62 [1, 5, 4, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_9 : (((chunkList 10 62 [1, 5, 4, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_10 : (((chunkList 10 62 [1, 5, 4, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_11 : (((chunkList 10 62 [1, 5, 4, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_12 : (((chunkList 10 62 [1, 5, 4, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_13 : (((chunkList 10 62 [1, 5, 4, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575_14 : (((chunkList 10 62 [1, 5, 4, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_575 : (((permsInBallAux 4 0 62 (List.range 10)).drop 575).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 575).take 1 = [[1, 5, 4, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 15 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_575_0
    · exact ball11_pre_575_1
    · exact ball11_pre_575_2
    · exact ball11_pre_575_3
    · exact ball11_pre_575_4
    · exact ball11_pre_575_5
    · exact ball11_pre_575_6
    · exact ball11_pre_575_7
    · exact ball11_pre_575_8
    · exact ball11_pre_575_9
    · exact ball11_pre_575_10
    · exact ball11_pre_575_11
    · exact ball11_pre_575_12
    · exact ball11_pre_575_13
    · exact ball11_pre_575_14
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_615 : (((permsInBallAux 4 0 62 (List.range 10)).drop 615).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_0 : (((chunkList 10 62 [1, 7, 0, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_1 : (((chunkList 10 62 [1, 7, 0, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_2 : (((chunkList 10 62 [1, 7, 0, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_3 : (((chunkList 10 62 [1, 7, 0, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_4 : (((chunkList 10 62 [1, 7, 0, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_5 : (((chunkList 10 62 [1, 7, 0, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_6 : (((chunkList 10 62 [1, 7, 0, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_7 : (((chunkList 10 62 [1, 7, 0, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_8 : (((chunkList 10 62 [1, 7, 0, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635_9 : (((chunkList 10 62 [1, 7, 0, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_635 : (((permsInBallAux 4 0 62 (List.range 10)).drop 635).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 635).take 1 = [[1, 7, 0, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 10 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_635_0
    · exact ball11_pre_635_1
    · exact ball11_pre_635_2
    · exact ball11_pre_635_3
    · exact ball11_pre_635_4
    · exact ball11_pre_635_5
    · exact ball11_pre_635_6
    · exact ball11_pre_635_7
    · exact ball11_pre_635_8
    · exact ball11_pre_635_9
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_654 : (((permsInBallAux 4 0 62 (List.range 10)).drop 654).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_680 : (((permsInBallAux 4 0 62 (List.range 10)).drop 680).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_0 : (((chunkList 10 62 [2, 1, 0, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_1 : (((chunkList 10 62 [2, 1, 0, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_2 : (((chunkList 10 62 [2, 1, 0, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_3 : (((chunkList 10 62 [2, 1, 0, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_4 : (((chunkList 10 62 [2, 1, 0, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_5 : (((chunkList 10 62 [2, 1, 0, 7]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_6 : (((chunkList 10 62 [2, 1, 0, 7]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_7 : (((chunkList 10 62 [2, 1, 0, 7]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_8 : (((chunkList 10 62 [2, 1, 0, 7]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_9 : (((chunkList 10 62 [2, 1, 0, 7]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_10 : (((chunkList 10 62 [2, 1, 0, 7]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_11 : (((chunkList 10 62 [2, 1, 0, 7]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_12 : (((chunkList 10 62 [2, 1, 0, 7]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_13 : (((chunkList 10 62 [2, 1, 0, 7]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_14 : (((chunkList 10 62 [2, 1, 0, 7]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_15 : (((chunkList 10 62 [2, 1, 0, 7]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_16 : (((chunkList 10 62 [2, 1, 0, 7]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_17 : (((chunkList 10 62 [2, 1, 0, 7]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_18 : (((chunkList 10 62 [2, 1, 0, 7]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_19 : (((chunkList 10 62 [2, 1, 0, 7]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_20 : (((chunkList 10 62 [2, 1, 0, 7]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_21 : (((chunkList 10 62 [2, 1, 0, 7]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_22 : (((chunkList 10 62 [2, 1, 0, 7]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_23 : (((chunkList 10 62 [2, 1, 0, 7]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_24 : (((chunkList 10 62 [2, 1, 0, 7]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_25 : (((chunkList 10 62 [2, 1, 0, 7]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_26 : (((chunkList 10 62 [2, 1, 0, 7]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_27 : (((chunkList 10 62 [2, 1, 0, 7]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_28 : (((chunkList 10 62 [2, 1, 0, 7]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_29 : (((chunkList 10 62 [2, 1, 0, 7]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_30 : (((chunkList 10 62 [2, 1, 0, 7]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741_31 : (((chunkList 10 62 [2, 1, 0, 7]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_741 : (((permsInBallAux 4 0 62 (List.range 10)).drop 741).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 741).take 1 = [[2, 1, 0, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 32 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_741_0
    · exact ball11_pre_741_1
    · exact ball11_pre_741_2
    · exact ball11_pre_741_3
    · exact ball11_pre_741_4
    · exact ball11_pre_741_5
    · exact ball11_pre_741_6
    · exact ball11_pre_741_7
    · exact ball11_pre_741_8
    · exact ball11_pre_741_9
    · exact ball11_pre_741_10
    · exact ball11_pre_741_11
    · exact ball11_pre_741_12
    · exact ball11_pre_741_13
    · exact ball11_pre_741_14
    · exact ball11_pre_741_15
    · exact ball11_pre_741_16
    · exact ball11_pre_741_17
    · exact ball11_pre_741_18
    · exact ball11_pre_741_19
    · exact ball11_pre_741_20
    · exact ball11_pre_741_21
    · exact ball11_pre_741_22
    · exact ball11_pre_741_23
    · exact ball11_pre_741_24
    · exact ball11_pre_741_25
    · exact ball11_pre_741_26
    · exact ball11_pre_741_27
    · exact ball11_pre_741_28
    · exact ball11_pre_741_29
    · exact ball11_pre_741_30
    · exact ball11_pre_741_31
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_756_0 : (((chunkList 10 62 [2, 1, 4, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_756_1 : (((chunkList 10 62 [2, 1, 4, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_756 : (((permsInBallAux 4 0 62 (List.range 10)).drop 756).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 756).take 1 = [[2, 1, 4, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_756_0
    · exact ball11_pre_756_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_777 : (((permsInBallAux 4 0 62 (List.range 10)).drop 777).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_830 : (((permsInBallAux 4 0 62 (List.range 10)).drop 830).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_877 : (((permsInBallAux 4 0 62 (List.range 10)).drop 877).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_918 : (((permsInBallAux 4 0 62 (List.range 10)).drop 918).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_954 : (((permsInBallAux 4 0 62 (List.range 10)).drop 954).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_984 : (((permsInBallAux 4 0 62 (List.range 10)).drop 984).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1041 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1041).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1097 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1097).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_0 : (((chunkList 10 62 [3, 2, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_1 : (((chunkList 10 62 [3, 2, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_2 : (((chunkList 10 62 [3, 2, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_3 : (((chunkList 10 62 [3, 2, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_4 : (((chunkList 10 62 [3, 2, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_5 : (((chunkList 10 62 [3, 2, 1, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_6 : (((chunkList 10 62 [3, 2, 1, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_7 : (((chunkList 10 62 [3, 2, 1, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_8 : (((chunkList 10 62 [3, 2, 1, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_9 : (((chunkList 10 62 [3, 2, 1, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_10 : (((chunkList 10 62 [3, 2, 1, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_11 : (((chunkList 10 62 [3, 2, 1, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_12 : (((chunkList 10 62 [3, 2, 1, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_13 : (((chunkList 10 62 [3, 2, 1, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_14 : (((chunkList 10 62 [3, 2, 1, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_15 : (((chunkList 10 62 [3, 2, 1, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_16 : (((chunkList 10 62 [3, 2, 1, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_17 : (((chunkList 10 62 [3, 2, 1, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_18 : (((chunkList 10 62 [3, 2, 1, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_19 : (((chunkList 10 62 [3, 2, 1, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_20 : (((chunkList 10 62 [3, 2, 1, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_21 : (((chunkList 10 62 [3, 2, 1, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_22 : (((chunkList 10 62 [3, 2, 1, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_23 : (((chunkList 10 62 [3, 2, 1, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_24 : (((chunkList 10 62 [3, 2, 1, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_25 : (((chunkList 10 62 [3, 2, 1, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_26 : (((chunkList 10 62 [3, 2, 1, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_27 : (((chunkList 10 62 [3, 2, 1, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_28 : (((chunkList 10 62 [3, 2, 1, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_29 : (((chunkList 10 62 [3, 2, 1, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_30 : (((chunkList 10 62 [3, 2, 1, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_31 : (((chunkList 10 62 [3, 2, 1, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_32 : (((chunkList 10 62 [3, 2, 1, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_33 : (((chunkList 10 62 [3, 2, 1, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_34 : (((chunkList 10 62 [3, 2, 1, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_35 : (((chunkList 10 62 [3, 2, 1, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_36 : (((chunkList 10 62 [3, 2, 1, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_37 : (((chunkList 10 62 [3, 2, 1, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_38 : (((chunkList 10 62 [3, 2, 1, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_39 : (((chunkList 10 62 [3, 2, 1, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_40 : (((chunkList 10 62 [3, 2, 1, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_41 : (((chunkList 10 62 [3, 2, 1, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_42 : (((chunkList 10 62 [3, 2, 1, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_43 : (((chunkList 10 62 [3, 2, 1, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_44 : (((chunkList 10 62 [3, 2, 1, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_45 : (((chunkList 10 62 [3, 2, 1, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_46 : (((chunkList 10 62 [3, 2, 1, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_47 : (((chunkList 10 62 [3, 2, 1, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_48 : (((chunkList 10 62 [3, 2, 1, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_49 : (((chunkList 10 62 [3, 2, 1, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_50 : (((chunkList 10 62 [3, 2, 1, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_51 : (((chunkList 10 62 [3, 2, 1, 0]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_52 : (((chunkList 10 62 [3, 2, 1, 0]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_53 : (((chunkList 10 62 [3, 2, 1, 0]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_54 : (((chunkList 10 62 [3, 2, 1, 0]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_55 : (((chunkList 10 62 [3, 2, 1, 0]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_56 : (((chunkList 10 62 [3, 2, 1, 0]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_57 : (((chunkList 10 62 [3, 2, 1, 0]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_58 : (((chunkList 10 62 [3, 2, 1, 0]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_59 : (((chunkList 10 62 [3, 2, 1, 0]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108_60 : (((chunkList 10 62 [3, 2, 1, 0]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1108 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1108).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1108).take 1 = [[3, 2, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 61 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1108_0
    · exact ball11_pre_1108_1
    · exact ball11_pre_1108_2
    · exact ball11_pre_1108_3
    · exact ball11_pre_1108_4
    · exact ball11_pre_1108_5
    · exact ball11_pre_1108_6
    · exact ball11_pre_1108_7
    · exact ball11_pre_1108_8
    · exact ball11_pre_1108_9
    · exact ball11_pre_1108_10
    · exact ball11_pre_1108_11
    · exact ball11_pre_1108_12
    · exact ball11_pre_1108_13
    · exact ball11_pre_1108_14
    · exact ball11_pre_1108_15
    · exact ball11_pre_1108_16
    · exact ball11_pre_1108_17
    · exact ball11_pre_1108_18
    · exact ball11_pre_1108_19
    · exact ball11_pre_1108_20
    · exact ball11_pre_1108_21
    · exact ball11_pre_1108_22
    · exact ball11_pre_1108_23
    · exact ball11_pre_1108_24
    · exact ball11_pre_1108_25
    · exact ball11_pre_1108_26
    · exact ball11_pre_1108_27
    · exact ball11_pre_1108_28
    · exact ball11_pre_1108_29
    · exact ball11_pre_1108_30
    · exact ball11_pre_1108_31
    · exact ball11_pre_1108_32
    · exact ball11_pre_1108_33
    · exact ball11_pre_1108_34
    · exact ball11_pre_1108_35
    · exact ball11_pre_1108_36
    · exact ball11_pre_1108_37
    · exact ball11_pre_1108_38
    · exact ball11_pre_1108_39
    · exact ball11_pre_1108_40
    · exact ball11_pre_1108_41
    · exact ball11_pre_1108_42
    · exact ball11_pre_1108_43
    · exact ball11_pre_1108_44
    · exact ball11_pre_1108_45
    · exact ball11_pre_1108_46
    · exact ball11_pre_1108_47
    · exact ball11_pre_1108_48
    · exact ball11_pre_1108_49
    · exact ball11_pre_1108_50
    · exact ball11_pre_1108_51
    · exact ball11_pre_1108_52
    · exact ball11_pre_1108_53
    · exact ball11_pre_1108_54
    · exact ball11_pre_1108_55
    · exact ball11_pre_1108_56
    · exact ball11_pre_1108_57
    · exact ball11_pre_1108_58
    · exact ball11_pre_1108_59
    · exact ball11_pre_1108_60
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1113_0 : (((chunkList 10 62 [3, 2, 1, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1113_1 : (((chunkList 10 62 [3, 2, 1, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1113 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1113).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1113).take 1 = [[3, 2, 1, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1113_0
    · exact ball11_pre_1113_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1145 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1145).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1187 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1187).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1224 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1224).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1239_0 : (((chunkList 10 62 [3, 6, 2, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1239_1 : (((chunkList 10 62 [3, 6, 2, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1239_2 : (((chunkList 10 62 [3, 6, 2, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1239 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1239).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1239).take 1 = [[3, 6, 2, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1239_0
    · exact ball11_pre_1239_1
    · exact ball11_pre_1239_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1256 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1256).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1283 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1283).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_0 : (((chunkList 10 62 [4, 0, 2, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_1 : (((chunkList 10 62 [4, 0, 2, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_2 : (((chunkList 10 62 [4, 0, 2, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_3 : (((chunkList 10 62 [4, 0, 2, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_4 : (((chunkList 10 62 [4, 0, 2, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_5 : (((chunkList 10 62 [4, 0, 2, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_6 : (((chunkList 10 62 [4, 0, 2, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_7 : (((chunkList 10 62 [4, 0, 2, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_8 : (((chunkList 10 62 [4, 0, 2, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_9 : (((chunkList 10 62 [4, 0, 2, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_10 : (((chunkList 10 62 [4, 0, 2, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_11 : (((chunkList 10 62 [4, 0, 2, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_12 : (((chunkList 10 62 [4, 0, 2, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_13 : (((chunkList 10 62 [4, 0, 2, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_14 : (((chunkList 10 62 [4, 0, 2, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_15 : (((chunkList 10 62 [4, 0, 2, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_16 : (((chunkList 10 62 [4, 0, 2, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_17 : (((chunkList 10 62 [4, 0, 2, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_18 : (((chunkList 10 62 [4, 0, 2, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_19 : (((chunkList 10 62 [4, 0, 2, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_20 : (((chunkList 10 62 [4, 0, 2, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_21 : (((chunkList 10 62 [4, 0, 2, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_22 : (((chunkList 10 62 [4, 0, 2, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_23 : (((chunkList 10 62 [4, 0, 2, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_24 : (((chunkList 10 62 [4, 0, 2, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_25 : (((chunkList 10 62 [4, 0, 2, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_26 : (((chunkList 10 62 [4, 0, 2, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_27 : (((chunkList 10 62 [4, 0, 2, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_28 : (((chunkList 10 62 [4, 0, 2, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295_29 : (((chunkList 10 62 [4, 0, 2, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1295 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1295).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1295).take 1 = [[4, 0, 2, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 30 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1295_0
    · exact ball11_pre_1295_1
    · exact ball11_pre_1295_2
    · exact ball11_pre_1295_3
    · exact ball11_pre_1295_4
    · exact ball11_pre_1295_5
    · exact ball11_pre_1295_6
    · exact ball11_pre_1295_7
    · exact ball11_pre_1295_8
    · exact ball11_pre_1295_9
    · exact ball11_pre_1295_10
    · exact ball11_pre_1295_11
    · exact ball11_pre_1295_12
    · exact ball11_pre_1295_13
    · exact ball11_pre_1295_14
    · exact ball11_pre_1295_15
    · exact ball11_pre_1295_16
    · exact ball11_pre_1295_17
    · exact ball11_pre_1295_18
    · exact ball11_pre_1295_19
    · exact ball11_pre_1295_20
    · exact ball11_pre_1295_21
    · exact ball11_pre_1295_22
    · exact ball11_pre_1295_23
    · exact ball11_pre_1295_24
    · exact ball11_pre_1295_25
    · exact ball11_pre_1295_26
    · exact ball11_pre_1295_27
    · exact ball11_pre_1295_28
    · exact ball11_pre_1295_29
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1299 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1299).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1350 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1350).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_0 : (((chunkList 10 62 [4, 1, 5, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_1 : (((chunkList 10 62 [4, 1, 5, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_2 : (((chunkList 10 62 [4, 1, 5, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_3 : (((chunkList 10 62 [4, 1, 5, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_4 : (((chunkList 10 62 [4, 1, 5, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_5 : (((chunkList 10 62 [4, 1, 5, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_6 : (((chunkList 10 62 [4, 1, 5, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_7 : (((chunkList 10 62 [4, 1, 5, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_8 : (((chunkList 10 62 [4, 1, 5, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_9 : (((chunkList 10 62 [4, 1, 5, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352_10 : (((chunkList 10 62 [4, 1, 5, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1352 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1352).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1352).take 1 = [[4, 1, 5, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1352_0
    · exact ball11_pre_1352_1
    · exact ball11_pre_1352_2
    · exact ball11_pre_1352_3
    · exact ball11_pre_1352_4
    · exact ball11_pre_1352_5
    · exact ball11_pre_1352_6
    · exact ball11_pre_1352_7
    · exact ball11_pre_1352_8
    · exact ball11_pre_1352_9
    · exact ball11_pre_1352_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_0 : (((chunkList 10 62 [4, 2, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_1 : (((chunkList 10 62 [4, 2, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_2 : (((chunkList 10 62 [4, 2, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_3 : (((chunkList 10 62 [4, 2, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_4 : (((chunkList 10 62 [4, 2, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_5 : (((chunkList 10 62 [4, 2, 1, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_6 : (((chunkList 10 62 [4, 2, 1, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_7 : (((chunkList 10 62 [4, 2, 1, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_8 : (((chunkList 10 62 [4, 2, 1, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_9 : (((chunkList 10 62 [4, 2, 1, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_10 : (((chunkList 10 62 [4, 2, 1, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_11 : (((chunkList 10 62 [4, 2, 1, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_12 : (((chunkList 10 62 [4, 2, 1, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_13 : (((chunkList 10 62 [4, 2, 1, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_14 : (((chunkList 10 62 [4, 2, 1, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_15 : (((chunkList 10 62 [4, 2, 1, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_16 : (((chunkList 10 62 [4, 2, 1, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_17 : (((chunkList 10 62 [4, 2, 1, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_18 : (((chunkList 10 62 [4, 2, 1, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_19 : (((chunkList 10 62 [4, 2, 1, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_20 : (((chunkList 10 62 [4, 2, 1, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_21 : (((chunkList 10 62 [4, 2, 1, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_22 : (((chunkList 10 62 [4, 2, 1, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_23 : (((chunkList 10 62 [4, 2, 1, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_24 : (((chunkList 10 62 [4, 2, 1, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_25 : (((chunkList 10 62 [4, 2, 1, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_26 : (((chunkList 10 62 [4, 2, 1, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_27 : (((chunkList 10 62 [4, 2, 1, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_28 : (((chunkList 10 62 [4, 2, 1, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_29 : (((chunkList 10 62 [4, 2, 1, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_30 : (((chunkList 10 62 [4, 2, 1, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_31 : (((chunkList 10 62 [4, 2, 1, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_32 : (((chunkList 10 62 [4, 2, 1, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_33 : (((chunkList 10 62 [4, 2, 1, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_34 : (((chunkList 10 62 [4, 2, 1, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_35 : (((chunkList 10 62 [4, 2, 1, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382_36 : (((chunkList 10 62 [4, 2, 1, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1382 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1382).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1382).take 1 = [[4, 2, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 37 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1382_0
    · exact ball11_pre_1382_1
    · exact ball11_pre_1382_2
    · exact ball11_pre_1382_3
    · exact ball11_pre_1382_4
    · exact ball11_pre_1382_5
    · exact ball11_pre_1382_6
    · exact ball11_pre_1382_7
    · exact ball11_pre_1382_8
    · exact ball11_pre_1382_9
    · exact ball11_pre_1382_10
    · exact ball11_pre_1382_11
    · exact ball11_pre_1382_12
    · exact ball11_pre_1382_13
    · exact ball11_pre_1382_14
    · exact ball11_pre_1382_15
    · exact ball11_pre_1382_16
    · exact ball11_pre_1382_17
    · exact ball11_pre_1382_18
    · exact ball11_pre_1382_19
    · exact ball11_pre_1382_20
    · exact ball11_pre_1382_21
    · exact ball11_pre_1382_22
    · exact ball11_pre_1382_23
    · exact ball11_pre_1382_24
    · exact ball11_pre_1382_25
    · exact ball11_pre_1382_26
    · exact ball11_pre_1382_27
    · exact ball11_pre_1382_28
    · exact ball11_pre_1382_29
    · exact ball11_pre_1382_30
    · exact ball11_pre_1382_31
    · exact ball11_pre_1382_32
    · exact ball11_pre_1382_33
    · exact ball11_pre_1382_34
    · exact ball11_pre_1382_35
    · exact ball11_pre_1382_36
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1399 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1399).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1438 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1438).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1471 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1471).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1492 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1492).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1502 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1502).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1526 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1526).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1569 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1569).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1576 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1576).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_0 : (((chunkList 10 62 [5, 1, 2, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_1 : (((chunkList 10 62 [5, 1, 2, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_2 : (((chunkList 10 62 [5, 1, 2, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_3 : (((chunkList 10 62 [5, 1, 2, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_4 : (((chunkList 10 62 [5, 1, 2, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_5 : (((chunkList 10 62 [5, 1, 2, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_6 : (((chunkList 10 62 [5, 1, 2, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_7 : (((chunkList 10 62 [5, 1, 2, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_8 : (((chunkList 10 62 [5, 1, 2, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_9 : (((chunkList 10 62 [5, 1, 2, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_10 : (((chunkList 10 62 [5, 1, 2, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_11 : (((chunkList 10 62 [5, 1, 2, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_12 : (((chunkList 10 62 [5, 1, 2, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_13 : (((chunkList 10 62 [5, 1, 2, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_14 : (((chunkList 10 62 [5, 1, 2, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_15 : (((chunkList 10 62 [5, 1, 2, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_16 : (((chunkList 10 62 [5, 1, 2, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_17 : (((chunkList 10 62 [5, 1, 2, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_18 : (((chunkList 10 62 [5, 1, 2, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_19 : (((chunkList 10 62 [5, 1, 2, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578_20 : (((chunkList 10 62 [5, 1, 2, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1578 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1578).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1578).take 1 = [[5, 1, 2, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 21 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1578_0
    · exact ball11_pre_1578_1
    · exact ball11_pre_1578_2
    · exact ball11_pre_1578_3
    · exact ball11_pre_1578_4
    · exact ball11_pre_1578_5
    · exact ball11_pre_1578_6
    · exact ball11_pre_1578_7
    · exact ball11_pre_1578_8
    · exact ball11_pre_1578_9
    · exact ball11_pre_1578_10
    · exact ball11_pre_1578_11
    · exact ball11_pre_1578_12
    · exact ball11_pre_1578_13
    · exact ball11_pre_1578_14
    · exact ball11_pre_1578_15
    · exact ball11_pre_1578_16
    · exact ball11_pre_1578_17
    · exact ball11_pre_1578_18
    · exact ball11_pre_1578_19
    · exact ball11_pre_1578_20
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_0 : (((chunkList 10 62 [5, 1, 4, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_1 : (((chunkList 10 62 [5, 1, 4, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_2 : (((chunkList 10 62 [5, 1, 4, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_3 : (((chunkList 10 62 [5, 1, 4, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_4 : (((chunkList 10 62 [5, 1, 4, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_5 : (((chunkList 10 62 [5, 1, 4, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_6 : (((chunkList 10 62 [5, 1, 4, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592_7 : (((chunkList 10 62 [5, 1, 4, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1592 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1592).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1592).take 1 = [[5, 1, 4, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1592_0
    · exact ball11_pre_1592_1
    · exact ball11_pre_1592_2
    · exact ball11_pre_1592_3
    · exact ball11_pre_1592_4
    · exact ball11_pre_1592_5
    · exact ball11_pre_1592_6
    · exact ball11_pre_1592_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1609 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1609).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_0 : (((chunkList 10 62 [5, 2, 1, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_1 : (((chunkList 10 62 [5, 2, 1, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_2 : (((chunkList 10 62 [5, 2, 1, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_3 : (((chunkList 10 62 [5, 2, 1, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_4 : (((chunkList 10 62 [5, 2, 1, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_5 : (((chunkList 10 62 [5, 2, 1, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_6 : (((chunkList 10 62 [5, 2, 1, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618_7 : (((chunkList 10 62 [5, 2, 1, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1618 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1618).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1618).take 1 = [[5, 2, 1, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1618_0
    · exact ball11_pre_1618_1
    · exact ball11_pre_1618_2
    · exact ball11_pre_1618_3
    · exact ball11_pre_1618_4
    · exact ball11_pre_1618_5
    · exact ball11_pre_1618_6
    · exact ball11_pre_1618_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1650 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1650).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1664 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1664).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1665 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1665).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1679_0 : (((chunkList 10 62 [5, 4, 0, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1679_1 : (((chunkList 10 62 [5, 4, 0, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1679_2 : (((chunkList 10 62 [5, 4, 0, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1679_3 : (((chunkList 10 62 [5, 4, 0, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1679 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1679).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1679).take 1 = [[5, 4, 0, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1679_0
    · exact ball11_pre_1679_1
    · exact ball11_pre_1679_2
    · exact ball11_pre_1679_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1688 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1688).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1715 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1715).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1754 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1754).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1759_0 : (((chunkList 10 62 [6, 1, 0, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1759_1 : (((chunkList 10 62 [6, 1, 0, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1759 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1759).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1759).take 1 = [[6, 1, 0, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1759_0
    · exact ball11_pre_1759_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1798 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1798).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1828 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1828).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1853 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1853).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1880 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1880).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1910 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1910).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1935 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1935).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1959 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1959).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

end ToeplitzPerm
