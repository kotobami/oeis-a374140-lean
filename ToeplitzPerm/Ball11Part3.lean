import ToeplitzPerm.SmallCasesExt11

/-! In-kernel Ryser checks for `n = 11` (Δ-ball `2Δ ≤ 62`, length-4 prefixes, file 3 of 24).
Chunks with more than 8 permutations are split into sub-blocks. Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_0 : (((chunkList 10 62 [0, 1, 8, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_1 : (((chunkList 10 62 [0, 1, 8, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_2 : (((chunkList 10 62 [0, 1, 8, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_3 : (((chunkList 10 62 [0, 1, 8, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_4 : (((chunkList 10 62 [0, 1, 8, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44_5 : (((chunkList 10 62 [0, 1, 8, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_44 : (((permsInBallAux 4 0 62 (List.range 10)).drop 44).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 44).take 1 = [[0, 1, 8, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_44_0
    · exact ball11_pre_44_1
    · exact ball11_pre_44_2
    · exact ball11_pre_44_3
    · exact ball11_pre_44_4
    · exact ball11_pre_44_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_48_0 : (((chunkList 10 62 [0, 1, 9, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_48_1 : (((chunkList 10 62 [0, 1, 9, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_48_2 : (((chunkList 10 62 [0, 1, 9, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_48 : (((permsInBallAux 4 0 62 (List.range 10)).drop 48).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 48).take 1 = [[0, 1, 9, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_48_0
    · exact ball11_pre_48_1
    · exact ball11_pre_48_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_0 : (((chunkList 10 62 [0, 2, 4, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_1 : (((chunkList 10 62 [0, 2, 4, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_2 : (((chunkList 10 62 [0, 2, 4, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_3 : (((chunkList 10 62 [0, 2, 4, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_4 : (((chunkList 10 62 [0, 2, 4, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_5 : (((chunkList 10 62 [0, 2, 4, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_6 : (((chunkList 10 62 [0, 2, 4, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_7 : (((chunkList 10 62 [0, 2, 4, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_8 : (((chunkList 10 62 [0, 2, 4, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_9 : (((chunkList 10 62 [0, 2, 4, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_10 : (((chunkList 10 62 [0, 2, 4, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_11 : (((chunkList 10 62 [0, 2, 4, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_12 : (((chunkList 10 62 [0, 2, 4, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_13 : (((chunkList 10 62 [0, 2, 4, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_14 : (((chunkList 10 62 [0, 2, 4, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_15 : (((chunkList 10 62 [0, 2, 4, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_16 : (((chunkList 10 62 [0, 2, 4, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_17 : (((chunkList 10 62 [0, 2, 4, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_18 : (((chunkList 10 62 [0, 2, 4, 5]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_19 : (((chunkList 10 62 [0, 2, 4, 5]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_20 : (((chunkList 10 62 [0, 2, 4, 5]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_21 : (((chunkList 10 62 [0, 2, 4, 5]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_22 : (((chunkList 10 62 [0, 2, 4, 5]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_23 : (((chunkList 10 62 [0, 2, 4, 5]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_24 : (((chunkList 10 62 [0, 2, 4, 5]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_25 : (((chunkList 10 62 [0, 2, 4, 5]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69_26 : (((chunkList 10 62 [0, 2, 4, 5]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_69 : (((permsInBallAux 4 0 62 (List.range 10)).drop 69).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 69).take 1 = [[0, 2, 4, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 27 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_69_0
    · exact ball11_pre_69_1
    · exact ball11_pre_69_2
    · exact ball11_pre_69_3
    · exact ball11_pre_69_4
    · exact ball11_pre_69_5
    · exact ball11_pre_69_6
    · exact ball11_pre_69_7
    · exact ball11_pre_69_8
    · exact ball11_pre_69_9
    · exact ball11_pre_69_10
    · exact ball11_pre_69_11
    · exact ball11_pre_69_12
    · exact ball11_pre_69_13
    · exact ball11_pre_69_14
    · exact ball11_pre_69_15
    · exact ball11_pre_69_16
    · exact ball11_pre_69_17
    · exact ball11_pre_69_18
    · exact ball11_pre_69_19
    · exact ball11_pre_69_20
    · exact ball11_pre_69_21
    · exact ball11_pre_69_22
    · exact ball11_pre_69_23
    · exact ball11_pre_69_24
    · exact ball11_pre_69_25
    · exact ball11_pre_69_26
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_0 : (((chunkList 10 62 [0, 2, 4, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_1 : (((chunkList 10 62 [0, 2, 4, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_2 : (((chunkList 10 62 [0, 2, 4, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_3 : (((chunkList 10 62 [0, 2, 4, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_4 : (((chunkList 10 62 [0, 2, 4, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_5 : (((chunkList 10 62 [0, 2, 4, 6]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_6 : (((chunkList 10 62 [0, 2, 4, 6]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_7 : (((chunkList 10 62 [0, 2, 4, 6]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_8 : (((chunkList 10 62 [0, 2, 4, 6]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_9 : (((chunkList 10 62 [0, 2, 4, 6]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_10 : (((chunkList 10 62 [0, 2, 4, 6]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_11 : (((chunkList 10 62 [0, 2, 4, 6]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_12 : (((chunkList 10 62 [0, 2, 4, 6]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_13 : (((chunkList 10 62 [0, 2, 4, 6]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_14 : (((chunkList 10 62 [0, 2, 4, 6]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_15 : (((chunkList 10 62 [0, 2, 4, 6]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_16 : (((chunkList 10 62 [0, 2, 4, 6]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_17 : (((chunkList 10 62 [0, 2, 4, 6]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_18 : (((chunkList 10 62 [0, 2, 4, 6]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70_19 : (((chunkList 10 62 [0, 2, 4, 6]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_70 : (((permsInBallAux 4 0 62 (List.range 10)).drop 70).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 70).take 1 = [[0, 2, 4, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 20 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_70_0
    · exact ball11_pre_70_1
    · exact ball11_pre_70_2
    · exact ball11_pre_70_3
    · exact ball11_pre_70_4
    · exact ball11_pre_70_5
    · exact ball11_pre_70_6
    · exact ball11_pre_70_7
    · exact ball11_pre_70_8
    · exact ball11_pre_70_9
    · exact ball11_pre_70_10
    · exact ball11_pre_70_11
    · exact ball11_pre_70_12
    · exact ball11_pre_70_13
    · exact ball11_pre_70_14
    · exact ball11_pre_70_15
    · exact ball11_pre_70_16
    · exact ball11_pre_70_17
    · exact ball11_pre_70_18
    · exact ball11_pre_70_19
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_80 : (((permsInBallAux 4 0 62 (List.range 10)).drop 80).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_0 : (((chunkList 10 62 [0, 2, 8, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_1 : (((chunkList 10 62 [0, 2, 8, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_2 : (((chunkList 10 62 [0, 2, 8, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_3 : (((chunkList 10 62 [0, 2, 8, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_4 : (((chunkList 10 62 [0, 2, 8, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_5 : (((chunkList 10 62 [0, 2, 8, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_6 : (((chunkList 10 62 [0, 2, 8, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_7 : (((chunkList 10 62 [0, 2, 8, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_8 : (((chunkList 10 62 [0, 2, 8, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_9 : (((chunkList 10 62 [0, 2, 8, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95_10 : (((chunkList 10 62 [0, 2, 8, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_95 : (((permsInBallAux 4 0 62 (List.range 10)).drop 95).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 95).take 1 = [[0, 2, 8, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_95_0
    · exact ball11_pre_95_1
    · exact ball11_pre_95_2
    · exact ball11_pre_95_3
    · exact ball11_pre_95_4
    · exact ball11_pre_95_5
    · exact ball11_pre_95_6
    · exact ball11_pre_95_7
    · exact ball11_pre_95_8
    · exact ball11_pre_95_9
    · exact ball11_pre_95_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_157 : (((permsInBallAux 4 0 62 (List.range 10)).drop 157).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_0 : (((chunkList 10 62 [0, 4, 1, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_1 : (((chunkList 10 62 [0, 4, 1, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_2 : (((chunkList 10 62 [0, 4, 1, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_3 : (((chunkList 10 62 [0, 4, 1, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_4 : (((chunkList 10 62 [0, 4, 1, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_5 : (((chunkList 10 62 [0, 4, 1, 6]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_6 : (((chunkList 10 62 [0, 4, 1, 6]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_7 : (((chunkList 10 62 [0, 4, 1, 6]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_8 : (((chunkList 10 62 [0, 4, 1, 6]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_9 : (((chunkList 10 62 [0, 4, 1, 6]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_10 : (((chunkList 10 62 [0, 4, 1, 6]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_11 : (((chunkList 10 62 [0, 4, 1, 6]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_12 : (((chunkList 10 62 [0, 4, 1, 6]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_13 : (((chunkList 10 62 [0, 4, 1, 6]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_14 : (((chunkList 10 62 [0, 4, 1, 6]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_15 : (((chunkList 10 62 [0, 4, 1, 6]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_16 : (((chunkList 10 62 [0, 4, 1, 6]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_17 : (((chunkList 10 62 [0, 4, 1, 6]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_18 : (((chunkList 10 62 [0, 4, 1, 6]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_19 : (((chunkList 10 62 [0, 4, 1, 6]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_20 : (((chunkList 10 62 [0, 4, 1, 6]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_21 : (((chunkList 10 62 [0, 4, 1, 6]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_22 : (((chunkList 10 62 [0, 4, 1, 6]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161_23 : (((chunkList 10 62 [0, 4, 1, 6]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_161 : (((permsInBallAux 4 0 62 (List.range 10)).drop 161).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 161).take 1 = [[0, 4, 1, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 24 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_161_0
    · exact ball11_pre_161_1
    · exact ball11_pre_161_2
    · exact ball11_pre_161_3
    · exact ball11_pre_161_4
    · exact ball11_pre_161_5
    · exact ball11_pre_161_6
    · exact ball11_pre_161_7
    · exact ball11_pre_161_8
    · exact ball11_pre_161_9
    · exact ball11_pre_161_10
    · exact ball11_pre_161_11
    · exact ball11_pre_161_12
    · exact ball11_pre_161_13
    · exact ball11_pre_161_14
    · exact ball11_pre_161_15
    · exact ball11_pre_161_16
    · exact ball11_pre_161_17
    · exact ball11_pre_161_18
    · exact ball11_pre_161_19
    · exact ball11_pre_161_20
    · exact ball11_pre_161_21
    · exact ball11_pre_161_22
    · exact ball11_pre_161_23
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_220_0 : (((chunkList 10 62 [0, 5, 2, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_220_1 : (((chunkList 10 62 [0, 5, 2, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_220_2 : (((chunkList 10 62 [0, 5, 2, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_220_3 : (((chunkList 10 62 [0, 5, 2, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_220 : (((permsInBallAux 4 0 62 (List.range 10)).drop 220).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 220).take 1 = [[0, 5, 2, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_220_0
    · exact ball11_pre_220_1
    · exact ball11_pre_220_2
    · exact ball11_pre_220_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_236 : (((permsInBallAux 4 0 62 (List.range 10)).drop 236).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_0 : (((chunkList 10 62 [0, 6, 1, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_1 : (((chunkList 10 62 [0, 6, 1, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_2 : (((chunkList 10 62 [0, 6, 1, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_3 : (((chunkList 10 62 [0, 6, 1, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_4 : (((chunkList 10 62 [0, 6, 1, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_5 : (((chunkList 10 62 [0, 6, 1, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_6 : (((chunkList 10 62 [0, 6, 1, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_7 : (((chunkList 10 62 [0, 6, 1, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_8 : (((chunkList 10 62 [0, 6, 1, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_9 : (((chunkList 10 62 [0, 6, 1, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_10 : (((chunkList 10 62 [0, 6, 1, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_11 : (((chunkList 10 62 [0, 6, 1, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_12 : (((chunkList 10 62 [0, 6, 1, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_13 : (((chunkList 10 62 [0, 6, 1, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_14 : (((chunkList 10 62 [0, 6, 1, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_15 : (((chunkList 10 62 [0, 6, 1, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_16 : (((chunkList 10 62 [0, 6, 1, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_17 : (((chunkList 10 62 [0, 6, 1, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_18 : (((chunkList 10 62 [0, 6, 1, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_19 : (((chunkList 10 62 [0, 6, 1, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254_20 : (((chunkList 10 62 [0, 6, 1, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_254 : (((permsInBallAux 4 0 62 (List.range 10)).drop 254).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 254).take 1 = [[0, 6, 1, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 21 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_254_0
    · exact ball11_pre_254_1
    · exact ball11_pre_254_2
    · exact ball11_pre_254_3
    · exact ball11_pre_254_4
    · exact ball11_pre_254_5
    · exact ball11_pre_254_6
    · exact ball11_pre_254_7
    · exact ball11_pre_254_8
    · exact ball11_pre_254_9
    · exact ball11_pre_254_10
    · exact ball11_pre_254_11
    · exact ball11_pre_254_12
    · exact ball11_pre_254_13
    · exact ball11_pre_254_14
    · exact ball11_pre_254_15
    · exact ball11_pre_254_16
    · exact ball11_pre_254_17
    · exact ball11_pre_254_18
    · exact ball11_pre_254_19
    · exact ball11_pre_254_20
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_282_0 : (((chunkList 10 62 [0, 6, 5, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_282_1 : (((chunkList 10 62 [0, 6, 5, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_282 : (((permsInBallAux 4 0 62 (List.range 10)).drop 282).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 282).take 1 = [[0, 6, 5, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_282_0
    · exact ball11_pre_282_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_288 : (((permsInBallAux 4 0 62 (List.range 10)).drop 288).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_0 : (((chunkList 10 62 [0, 7, 1, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_1 : (((chunkList 10 62 [0, 7, 1, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_2 : (((chunkList 10 62 [0, 7, 1, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_3 : (((chunkList 10 62 [0, 7, 1, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_4 : (((chunkList 10 62 [0, 7, 1, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_5 : (((chunkList 10 62 [0, 7, 1, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_6 : (((chunkList 10 62 [0, 7, 1, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_7 : (((chunkList 10 62 [0, 7, 1, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_8 : (((chunkList 10 62 [0, 7, 1, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_9 : (((chunkList 10 62 [0, 7, 1, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_10 : (((chunkList 10 62 [0, 7, 1, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_11 : (((chunkList 10 62 [0, 7, 1, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_12 : (((chunkList 10 62 [0, 7, 1, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_13 : (((chunkList 10 62 [0, 7, 1, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294_14 : (((chunkList 10 62 [0, 7, 1, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_294 : (((permsInBallAux 4 0 62 (List.range 10)).drop 294).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 294).take 1 = [[0, 7, 1, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 15 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_294_0
    · exact ball11_pre_294_1
    · exact ball11_pre_294_2
    · exact ball11_pre_294_3
    · exact ball11_pre_294_4
    · exact ball11_pre_294_5
    · exact ball11_pre_294_6
    · exact ball11_pre_294_7
    · exact ball11_pre_294_8
    · exact ball11_pre_294_9
    · exact ball11_pre_294_10
    · exact ball11_pre_294_11
    · exact ball11_pre_294_12
    · exact ball11_pre_294_13
    · exact ball11_pre_294_14
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_331 : (((permsInBallAux 4 0 62 (List.range 10)).drop 331).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_337 : (((permsInBallAux 4 0 62 (List.range 10)).drop 337).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_0 : (((chunkList 10 62 [1, 0, 2, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_1 : (((chunkList 10 62 [1, 0, 2, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_2 : (((chunkList 10 62 [1, 0, 2, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_3 : (((chunkList 10 62 [1, 0, 2, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_4 : (((chunkList 10 62 [1, 0, 2, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_5 : (((chunkList 10 62 [1, 0, 2, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_6 : (((chunkList 10 62 [1, 0, 2, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_7 : (((chunkList 10 62 [1, 0, 2, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_8 : (((chunkList 10 62 [1, 0, 2, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_9 : (((chunkList 10 62 [1, 0, 2, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_10 : (((chunkList 10 62 [1, 0, 2, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_11 : (((chunkList 10 62 [1, 0, 2, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_12 : (((chunkList 10 62 [1, 0, 2, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_13 : (((chunkList 10 62 [1, 0, 2, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_14 : (((chunkList 10 62 [1, 0, 2, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_15 : (((chunkList 10 62 [1, 0, 2, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_16 : (((chunkList 10 62 [1, 0, 2, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_17 : (((chunkList 10 62 [1, 0, 2, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_18 : (((chunkList 10 62 [1, 0, 2, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_19 : (((chunkList 10 62 [1, 0, 2, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_20 : (((chunkList 10 62 [1, 0, 2, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_21 : (((chunkList 10 62 [1, 0, 2, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_22 : (((chunkList 10 62 [1, 0, 2, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_23 : (((chunkList 10 62 [1, 0, 2, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_24 : (((chunkList 10 62 [1, 0, 2, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_25 : (((chunkList 10 62 [1, 0, 2, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_26 : (((chunkList 10 62 [1, 0, 2, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_27 : (((chunkList 10 62 [1, 0, 2, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_28 : (((chunkList 10 62 [1, 0, 2, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_29 : (((chunkList 10 62 [1, 0, 2, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_30 : (((chunkList 10 62 [1, 0, 2, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_31 : (((chunkList 10 62 [1, 0, 2, 3]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_32 : (((chunkList 10 62 [1, 0, 2, 3]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_33 : (((chunkList 10 62 [1, 0, 2, 3]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_34 : (((chunkList 10 62 [1, 0, 2, 3]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_35 : (((chunkList 10 62 [1, 0, 2, 3]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_36 : (((chunkList 10 62 [1, 0, 2, 3]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_37 : (((chunkList 10 62 [1, 0, 2, 3]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_38 : (((chunkList 10 62 [1, 0, 2, 3]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_39 : (((chunkList 10 62 [1, 0, 2, 3]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_40 : (((chunkList 10 62 [1, 0, 2, 3]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_41 : (((chunkList 10 62 [1, 0, 2, 3]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_42 : (((chunkList 10 62 [1, 0, 2, 3]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_43 : (((chunkList 10 62 [1, 0, 2, 3]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_44 : (((chunkList 10 62 [1, 0, 2, 3]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_45 : (((chunkList 10 62 [1, 0, 2, 3]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_46 : (((chunkList 10 62 [1, 0, 2, 3]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_47 : (((chunkList 10 62 [1, 0, 2, 3]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_48 : (((chunkList 10 62 [1, 0, 2, 3]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_49 : (((chunkList 10 62 [1, 0, 2, 3]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_50 : (((chunkList 10 62 [1, 0, 2, 3]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_51 : (((chunkList 10 62 [1, 0, 2, 3]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_52 : (((chunkList 10 62 [1, 0, 2, 3]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_53 : (((chunkList 10 62 [1, 0, 2, 3]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_54 : (((chunkList 10 62 [1, 0, 2, 3]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_55 : (((chunkList 10 62 [1, 0, 2, 3]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_56 : (((chunkList 10 62 [1, 0, 2, 3]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_57 : (((chunkList 10 62 [1, 0, 2, 3]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_58 : (((chunkList 10 62 [1, 0, 2, 3]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_59 : (((chunkList 10 62 [1, 0, 2, 3]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_60 : (((chunkList 10 62 [1, 0, 2, 3]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_61 : (((chunkList 10 62 [1, 0, 2, 3]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_62 : (((chunkList 10 62 [1, 0, 2, 3]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_63 : (((chunkList 10 62 [1, 0, 2, 3]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_64 : (((chunkList 10 62 [1, 0, 2, 3]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_65 : (((chunkList 10 62 [1, 0, 2, 3]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_66 : (((chunkList 10 62 [1, 0, 2, 3]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_67 : (((chunkList 10 62 [1, 0, 2, 3]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_68 : (((chunkList 10 62 [1, 0, 2, 3]).drop (68 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_69 : (((chunkList 10 62 [1, 0, 2, 3]).drop (69 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_70 : (((chunkList 10 62 [1, 0, 2, 3]).drop (70 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_71 : (((chunkList 10 62 [1, 0, 2, 3]).drop (71 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_72 : (((chunkList 10 62 [1, 0, 2, 3]).drop (72 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_73 : (((chunkList 10 62 [1, 0, 2, 3]).drop (73 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_74 : (((chunkList 10 62 [1, 0, 2, 3]).drop (74 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_75 : (((chunkList 10 62 [1, 0, 2, 3]).drop (75 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_76 : (((chunkList 10 62 [1, 0, 2, 3]).drop (76 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_77 : (((chunkList 10 62 [1, 0, 2, 3]).drop (77 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_78 : (((chunkList 10 62 [1, 0, 2, 3]).drop (78 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_79 : (((chunkList 10 62 [1, 0, 2, 3]).drop (79 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_80 : (((chunkList 10 62 [1, 0, 2, 3]).drop (80 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_81 : (((chunkList 10 62 [1, 0, 2, 3]).drop (81 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_82 : (((chunkList 10 62 [1, 0, 2, 3]).drop (82 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_83 : (((chunkList 10 62 [1, 0, 2, 3]).drop (83 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_84 : (((chunkList 10 62 [1, 0, 2, 3]).drop (84 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351_85 : (((chunkList 10 62 [1, 0, 2, 3]).drop (85 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_351 : (((permsInBallAux 4 0 62 (List.range 10)).drop 351).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 351).take 1 = [[1, 0, 2, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 86 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_351_0
    · exact ball11_pre_351_1
    · exact ball11_pre_351_2
    · exact ball11_pre_351_3
    · exact ball11_pre_351_4
    · exact ball11_pre_351_5
    · exact ball11_pre_351_6
    · exact ball11_pre_351_7
    · exact ball11_pre_351_8
    · exact ball11_pre_351_9
    · exact ball11_pre_351_10
    · exact ball11_pre_351_11
    · exact ball11_pre_351_12
    · exact ball11_pre_351_13
    · exact ball11_pre_351_14
    · exact ball11_pre_351_15
    · exact ball11_pre_351_16
    · exact ball11_pre_351_17
    · exact ball11_pre_351_18
    · exact ball11_pre_351_19
    · exact ball11_pre_351_20
    · exact ball11_pre_351_21
    · exact ball11_pre_351_22
    · exact ball11_pre_351_23
    · exact ball11_pre_351_24
    · exact ball11_pre_351_25
    · exact ball11_pre_351_26
    · exact ball11_pre_351_27
    · exact ball11_pre_351_28
    · exact ball11_pre_351_29
    · exact ball11_pre_351_30
    · exact ball11_pre_351_31
    · exact ball11_pre_351_32
    · exact ball11_pre_351_33
    · exact ball11_pre_351_34
    · exact ball11_pre_351_35
    · exact ball11_pre_351_36
    · exact ball11_pre_351_37
    · exact ball11_pre_351_38
    · exact ball11_pre_351_39
    · exact ball11_pre_351_40
    · exact ball11_pre_351_41
    · exact ball11_pre_351_42
    · exact ball11_pre_351_43
    · exact ball11_pre_351_44
    · exact ball11_pre_351_45
    · exact ball11_pre_351_46
    · exact ball11_pre_351_47
    · exact ball11_pre_351_48
    · exact ball11_pre_351_49
    · exact ball11_pre_351_50
    · exact ball11_pre_351_51
    · exact ball11_pre_351_52
    · exact ball11_pre_351_53
    · exact ball11_pre_351_54
    · exact ball11_pre_351_55
    · exact ball11_pre_351_56
    · exact ball11_pre_351_57
    · exact ball11_pre_351_58
    · exact ball11_pre_351_59
    · exact ball11_pre_351_60
    · exact ball11_pre_351_61
    · exact ball11_pre_351_62
    · exact ball11_pre_351_63
    · exact ball11_pre_351_64
    · exact ball11_pre_351_65
    · exact ball11_pre_351_66
    · exact ball11_pre_351_67
    · exact ball11_pre_351_68
    · exact ball11_pre_351_69
    · exact ball11_pre_351_70
    · exact ball11_pre_351_71
    · exact ball11_pre_351_72
    · exact ball11_pre_351_73
    · exact ball11_pre_351_74
    · exact ball11_pre_351_75
    · exact ball11_pre_351_76
    · exact ball11_pre_351_77
    · exact ball11_pre_351_78
    · exact ball11_pre_351_79
    · exact ball11_pre_351_80
    · exact ball11_pre_351_81
    · exact ball11_pre_351_82
    · exact ball11_pre_351_83
    · exact ball11_pre_351_84
    · exact ball11_pre_351_85
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_423 : (((permsInBallAux 4 0 62 (List.range 10)).drop 423).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_0 : (((chunkList 10 62 [1, 3, 5, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_1 : (((chunkList 10 62 [1, 3, 5, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_2 : (((chunkList 10 62 [1, 3, 5, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_3 : (((chunkList 10 62 [1, 3, 5, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_4 : (((chunkList 10 62 [1, 3, 5, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_5 : (((chunkList 10 62 [1, 3, 5, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_6 : (((chunkList 10 62 [1, 3, 5, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_7 : (((chunkList 10 62 [1, 3, 5, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_8 : (((chunkList 10 62 [1, 3, 5, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_9 : (((chunkList 10 62 [1, 3, 5, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_10 : (((chunkList 10 62 [1, 3, 5, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_11 : (((chunkList 10 62 [1, 3, 5, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_12 : (((chunkList 10 62 [1, 3, 5, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_13 : (((chunkList 10 62 [1, 3, 5, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_14 : (((chunkList 10 62 [1, 3, 5, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_15 : (((chunkList 10 62 [1, 3, 5, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_16 : (((chunkList 10 62 [1, 3, 5, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_17 : (((chunkList 10 62 [1, 3, 5, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_18 : (((chunkList 10 62 [1, 3, 5, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_19 : (((chunkList 10 62 [1, 3, 5, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_20 : (((chunkList 10 62 [1, 3, 5, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_21 : (((chunkList 10 62 [1, 3, 5, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_22 : (((chunkList 10 62 [1, 3, 5, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_23 : (((chunkList 10 62 [1, 3, 5, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_24 : (((chunkList 10 62 [1, 3, 5, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_25 : (((chunkList 10 62 [1, 3, 5, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476_26 : (((chunkList 10 62 [1, 3, 5, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_476 : (((permsInBallAux 4 0 62 (List.range 10)).drop 476).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 476).take 1 = [[1, 3, 5, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 27 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_476_0
    · exact ball11_pre_476_1
    · exact ball11_pre_476_2
    · exact ball11_pre_476_3
    · exact ball11_pre_476_4
    · exact ball11_pre_476_5
    · exact ball11_pre_476_6
    · exact ball11_pre_476_7
    · exact ball11_pre_476_8
    · exact ball11_pre_476_9
    · exact ball11_pre_476_10
    · exact ball11_pre_476_11
    · exact ball11_pre_476_12
    · exact ball11_pre_476_13
    · exact ball11_pre_476_14
    · exact ball11_pre_476_15
    · exact ball11_pre_476_16
    · exact ball11_pre_476_17
    · exact ball11_pre_476_18
    · exact ball11_pre_476_19
    · exact ball11_pre_476_20
    · exact ball11_pre_476_21
    · exact ball11_pre_476_22
    · exact ball11_pre_476_23
    · exact ball11_pre_476_24
    · exact ball11_pre_476_25
    · exact ball11_pre_476_26
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_499 : (((permsInBallAux 4 0 62 (List.range 10)).drop 499).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_0 : (((chunkList 10 62 [1, 4, 0, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_1 : (((chunkList 10 62 [1, 4, 0, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_2 : (((chunkList 10 62 [1, 4, 0, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_3 : (((chunkList 10 62 [1, 4, 0, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_4 : (((chunkList 10 62 [1, 4, 0, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_5 : (((chunkList 10 62 [1, 4, 0, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_6 : (((chunkList 10 62 [1, 4, 0, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_7 : (((chunkList 10 62 [1, 4, 0, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_8 : (((chunkList 10 62 [1, 4, 0, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_9 : (((chunkList 10 62 [1, 4, 0, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_10 : (((chunkList 10 62 [1, 4, 0, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_11 : (((chunkList 10 62 [1, 4, 0, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_12 : (((chunkList 10 62 [1, 4, 0, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_13 : (((chunkList 10 62 [1, 4, 0, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_14 : (((chunkList 10 62 [1, 4, 0, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_15 : (((chunkList 10 62 [1, 4, 0, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_16 : (((chunkList 10 62 [1, 4, 0, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_17 : (((chunkList 10 62 [1, 4, 0, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_18 : (((chunkList 10 62 [1, 4, 0, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_19 : (((chunkList 10 62 [1, 4, 0, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_20 : (((chunkList 10 62 [1, 4, 0, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_21 : (((chunkList 10 62 [1, 4, 0, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_22 : (((chunkList 10 62 [1, 4, 0, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_23 : (((chunkList 10 62 [1, 4, 0, 2]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_24 : (((chunkList 10 62 [1, 4, 0, 2]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_25 : (((chunkList 10 62 [1, 4, 0, 2]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_26 : (((chunkList 10 62 [1, 4, 0, 2]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_27 : (((chunkList 10 62 [1, 4, 0, 2]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_28 : (((chunkList 10 62 [1, 4, 0, 2]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_29 : (((chunkList 10 62 [1, 4, 0, 2]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_30 : (((chunkList 10 62 [1, 4, 0, 2]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_31 : (((chunkList 10 62 [1, 4, 0, 2]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_32 : (((chunkList 10 62 [1, 4, 0, 2]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_33 : (((chunkList 10 62 [1, 4, 0, 2]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_34 : (((chunkList 10 62 [1, 4, 0, 2]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_35 : (((chunkList 10 62 [1, 4, 0, 2]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_36 : (((chunkList 10 62 [1, 4, 0, 2]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_37 : (((chunkList 10 62 [1, 4, 0, 2]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_38 : (((chunkList 10 62 [1, 4, 0, 2]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_39 : (((chunkList 10 62 [1, 4, 0, 2]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_40 : (((chunkList 10 62 [1, 4, 0, 2]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_41 : (((chunkList 10 62 [1, 4, 0, 2]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_42 : (((chunkList 10 62 [1, 4, 0, 2]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_43 : (((chunkList 10 62 [1, 4, 0, 2]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_44 : (((chunkList 10 62 [1, 4, 0, 2]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_45 : (((chunkList 10 62 [1, 4, 0, 2]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_46 : (((chunkList 10 62 [1, 4, 0, 2]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_47 : (((chunkList 10 62 [1, 4, 0, 2]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_48 : (((chunkList 10 62 [1, 4, 0, 2]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_49 : (((chunkList 10 62 [1, 4, 0, 2]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_50 : (((chunkList 10 62 [1, 4, 0, 2]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_51 : (((chunkList 10 62 [1, 4, 0, 2]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_52 : (((chunkList 10 62 [1, 4, 0, 2]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_53 : (((chunkList 10 62 [1, 4, 0, 2]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_54 : (((chunkList 10 62 [1, 4, 0, 2]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_55 : (((chunkList 10 62 [1, 4, 0, 2]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_56 : (((chunkList 10 62 [1, 4, 0, 2]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505_57 : (((chunkList 10 62 [1, 4, 0, 2]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_505 : (((permsInBallAux 4 0 62 (List.range 10)).drop 505).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 505).take 1 = [[1, 4, 0, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 58 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_505_0
    · exact ball11_pre_505_1
    · exact ball11_pre_505_2
    · exact ball11_pre_505_3
    · exact ball11_pre_505_4
    · exact ball11_pre_505_5
    · exact ball11_pre_505_6
    · exact ball11_pre_505_7
    · exact ball11_pre_505_8
    · exact ball11_pre_505_9
    · exact ball11_pre_505_10
    · exact ball11_pre_505_11
    · exact ball11_pre_505_12
    · exact ball11_pre_505_13
    · exact ball11_pre_505_14
    · exact ball11_pre_505_15
    · exact ball11_pre_505_16
    · exact ball11_pre_505_17
    · exact ball11_pre_505_18
    · exact ball11_pre_505_19
    · exact ball11_pre_505_20
    · exact ball11_pre_505_21
    · exact ball11_pre_505_22
    · exact ball11_pre_505_23
    · exact ball11_pre_505_24
    · exact ball11_pre_505_25
    · exact ball11_pre_505_26
    · exact ball11_pre_505_27
    · exact ball11_pre_505_28
    · exact ball11_pre_505_29
    · exact ball11_pre_505_30
    · exact ball11_pre_505_31
    · exact ball11_pre_505_32
    · exact ball11_pre_505_33
    · exact ball11_pre_505_34
    · exact ball11_pre_505_35
    · exact ball11_pre_505_36
    · exact ball11_pre_505_37
    · exact ball11_pre_505_38
    · exact ball11_pre_505_39
    · exact ball11_pre_505_40
    · exact ball11_pre_505_41
    · exact ball11_pre_505_42
    · exact ball11_pre_505_43
    · exact ball11_pre_505_44
    · exact ball11_pre_505_45
    · exact ball11_pre_505_46
    · exact ball11_pre_505_47
    · exact ball11_pre_505_48
    · exact ball11_pre_505_49
    · exact ball11_pre_505_50
    · exact ball11_pre_505_51
    · exact ball11_pre_505_52
    · exact ball11_pre_505_53
    · exact ball11_pre_505_54
    · exact ball11_pre_505_55
    · exact ball11_pre_505_56
    · exact ball11_pre_505_57
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_551 : (((permsInBallAux 4 0 62 (List.range 10)).drop 551).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_583 : (((permsInBallAux 4 0 62 (List.range 10)).drop 583).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_596 : (((permsInBallAux 4 0 62 (List.range 10)).drop 596).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_0 : (((chunkList 10 62 [1, 6, 0, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_1 : (((chunkList 10 62 [1, 6, 0, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_2 : (((chunkList 10 62 [1, 6, 0, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_3 : (((chunkList 10 62 [1, 6, 0, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_4 : (((chunkList 10 62 [1, 6, 0, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_5 : (((chunkList 10 62 [1, 6, 0, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_6 : (((chunkList 10 62 [1, 6, 0, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_7 : (((chunkList 10 62 [1, 6, 0, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_8 : (((chunkList 10 62 [1, 6, 0, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_9 : (((chunkList 10 62 [1, 6, 0, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_10 : (((chunkList 10 62 [1, 6, 0, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_11 : (((chunkList 10 62 [1, 6, 0, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_12 : (((chunkList 10 62 [1, 6, 0, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_13 : (((chunkList 10 62 [1, 6, 0, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_14 : (((chunkList 10 62 [1, 6, 0, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_15 : (((chunkList 10 62 [1, 6, 0, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599_16 : (((chunkList 10 62 [1, 6, 0, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_599 : (((permsInBallAux 4 0 62 (List.range 10)).drop 599).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 599).take 1 = [[1, 6, 0, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 17 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_599_0
    · exact ball11_pre_599_1
    · exact ball11_pre_599_2
    · exact ball11_pre_599_3
    · exact ball11_pre_599_4
    · exact ball11_pre_599_5
    · exact ball11_pre_599_6
    · exact ball11_pre_599_7
    · exact ball11_pre_599_8
    · exact ball11_pre_599_9
    · exact ball11_pre_599_10
    · exact ball11_pre_599_11
    · exact ball11_pre_599_12
    · exact ball11_pre_599_13
    · exact ball11_pre_599_14
    · exact ball11_pre_599_15
    · exact ball11_pre_599_16
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_645 : (((permsInBallAux 4 0 62 (List.range 10)).drop 645).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_674 : (((permsInBallAux 4 0 62 (List.range 10)).drop 674).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_0 : (((chunkList 10 62 [2, 0, 5, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_1 : (((chunkList 10 62 [2, 0, 5, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_2 : (((chunkList 10 62 [2, 0, 5, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_3 : (((chunkList 10 62 [2, 0, 5, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_4 : (((chunkList 10 62 [2, 0, 5, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_5 : (((chunkList 10 62 [2, 0, 5, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_6 : (((chunkList 10 62 [2, 0, 5, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_7 : (((chunkList 10 62 [2, 0, 5, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_8 : (((chunkList 10 62 [2, 0, 5, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_9 : (((chunkList 10 62 [2, 0, 5, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_10 : (((chunkList 10 62 [2, 0, 5, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_11 : (((chunkList 10 62 [2, 0, 5, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_12 : (((chunkList 10 62 [2, 0, 5, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_13 : (((chunkList 10 62 [2, 0, 5, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_14 : (((chunkList 10 62 [2, 0, 5, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_15 : (((chunkList 10 62 [2, 0, 5, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_16 : (((chunkList 10 62 [2, 0, 5, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_17 : (((chunkList 10 62 [2, 0, 5, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_18 : (((chunkList 10 62 [2, 0, 5, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_19 : (((chunkList 10 62 [2, 0, 5, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_20 : (((chunkList 10 62 [2, 0, 5, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_21 : (((chunkList 10 62 [2, 0, 5, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_22 : (((chunkList 10 62 [2, 0, 5, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_23 : (((chunkList 10 62 [2, 0, 5, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_24 : (((chunkList 10 62 [2, 0, 5, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_25 : (((chunkList 10 62 [2, 0, 5, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_26 : (((chunkList 10 62 [2, 0, 5, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_27 : (((chunkList 10 62 [2, 0, 5, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_28 : (((chunkList 10 62 [2, 0, 5, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_29 : (((chunkList 10 62 [2, 0, 5, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_30 : (((chunkList 10 62 [2, 0, 5, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_31 : (((chunkList 10 62 [2, 0, 5, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_32 : (((chunkList 10 62 [2, 0, 5, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_33 : (((chunkList 10 62 [2, 0, 5, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_34 : (((chunkList 10 62 [2, 0, 5, 1]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_35 : (((chunkList 10 62 [2, 0, 5, 1]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_36 : (((chunkList 10 62 [2, 0, 5, 1]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_37 : (((chunkList 10 62 [2, 0, 5, 1]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_38 : (((chunkList 10 62 [2, 0, 5, 1]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_39 : (((chunkList 10 62 [2, 0, 5, 1]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_40 : (((chunkList 10 62 [2, 0, 5, 1]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_41 : (((chunkList 10 62 [2, 0, 5, 1]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_42 : (((chunkList 10 62 [2, 0, 5, 1]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_43 : (((chunkList 10 62 [2, 0, 5, 1]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707_44 : (((chunkList 10 62 [2, 0, 5, 1]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_707 : (((permsInBallAux 4 0 62 (List.range 10)).drop 707).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 707).take 1 = [[2, 0, 5, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 45 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_707_0
    · exact ball11_pre_707_1
    · exact ball11_pre_707_2
    · exact ball11_pre_707_3
    · exact ball11_pre_707_4
    · exact ball11_pre_707_5
    · exact ball11_pre_707_6
    · exact ball11_pre_707_7
    · exact ball11_pre_707_8
    · exact ball11_pre_707_9
    · exact ball11_pre_707_10
    · exact ball11_pre_707_11
    · exact ball11_pre_707_12
    · exact ball11_pre_707_13
    · exact ball11_pre_707_14
    · exact ball11_pre_707_15
    · exact ball11_pre_707_16
    · exact ball11_pre_707_17
    · exact ball11_pre_707_18
    · exact ball11_pre_707_19
    · exact ball11_pre_707_20
    · exact ball11_pre_707_21
    · exact ball11_pre_707_22
    · exact ball11_pre_707_23
    · exact ball11_pre_707_24
    · exact ball11_pre_707_25
    · exact ball11_pre_707_26
    · exact ball11_pre_707_27
    · exact ball11_pre_707_28
    · exact ball11_pre_707_29
    · exact ball11_pre_707_30
    · exact ball11_pre_707_31
    · exact ball11_pre_707_32
    · exact ball11_pre_707_33
    · exact ball11_pre_707_34
    · exact ball11_pre_707_35
    · exact ball11_pre_707_36
    · exact ball11_pre_707_37
    · exact ball11_pre_707_38
    · exact ball11_pre_707_39
    · exact ball11_pre_707_40
    · exact ball11_pre_707_41
    · exact ball11_pre_707_42
    · exact ball11_pre_707_43
    · exact ball11_pre_707_44
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_0 : (((chunkList 10 62 [2, 0, 7, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_1 : (((chunkList 10 62 [2, 0, 7, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_2 : (((chunkList 10 62 [2, 0, 7, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_3 : (((chunkList 10 62 [2, 0, 7, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_4 : (((chunkList 10 62 [2, 0, 7, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_5 : (((chunkList 10 62 [2, 0, 7, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_6 : (((chunkList 10 62 [2, 0, 7, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_7 : (((chunkList 10 62 [2, 0, 7, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_8 : (((chunkList 10 62 [2, 0, 7, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722_9 : (((chunkList 10 62 [2, 0, 7, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_722 : (((permsInBallAux 4 0 62 (List.range 10)).drop 722).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 722).take 1 = [[2, 0, 7, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 10 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_722_0
    · exact ball11_pre_722_1
    · exact ball11_pre_722_2
    · exact ball11_pre_722_3
    · exact ball11_pre_722_4
    · exact ball11_pre_722_5
    · exact ball11_pre_722_6
    · exact ball11_pre_722_7
    · exact ball11_pre_722_8
    · exact ball11_pre_722_9
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_0 : (((chunkList 10 62 [2, 0, 7, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_1 : (((chunkList 10 62 [2, 0, 7, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_2 : (((chunkList 10 62 [2, 0, 7, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_3 : (((chunkList 10 62 [2, 0, 7, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_4 : (((chunkList 10 62 [2, 0, 7, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723_5 : (((chunkList 10 62 [2, 0, 7, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_723 : (((permsInBallAux 4 0 62 (List.range 10)).drop 723).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 723).take 1 = [[2, 0, 7, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_723_0
    · exact ball11_pre_723_1
    · exact ball11_pre_723_2
    · exact ball11_pre_723_3
    · exact ball11_pre_723_4
    · exact ball11_pre_723_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_728_0 : (((chunkList 10 62 [2, 0, 8, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_728_1 : (((chunkList 10 62 [2, 0, 8, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_728_2 : (((chunkList 10 62 [2, 0, 8, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_728 : (((permsInBallAux 4 0 62 (List.range 10)).drop 728).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 728).take 1 = [[2, 0, 8, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_728_0
    · exact ball11_pre_728_1
    · exact ball11_pre_728_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_763 : (((permsInBallAux 4 0 62 (List.range 10)).drop 763).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_813 : (((permsInBallAux 4 0 62 (List.range 10)).drop 813).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_0 : (((chunkList 10 62 [2, 3, 6, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_1 : (((chunkList 10 62 [2, 3, 6, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_2 : (((chunkList 10 62 [2, 3, 6, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_3 : (((chunkList 10 62 [2, 3, 6, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_4 : (((chunkList 10 62 [2, 3, 6, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_5 : (((chunkList 10 62 [2, 3, 6, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_6 : (((chunkList 10 62 [2, 3, 6, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817_7 : (((chunkList 10 62 [2, 3, 6, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_817 : (((permsInBallAux 4 0 62 (List.range 10)).drop 817).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 817).take 1 = [[2, 3, 6, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_817_0
    · exact ball11_pre_817_1
    · exact ball11_pre_817_2
    · exact ball11_pre_817_3
    · exact ball11_pre_817_4
    · exact ball11_pre_817_5
    · exact ball11_pre_817_6
    · exact ball11_pre_817_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_822 : (((permsInBallAux 4 0 62 (List.range 10)).drop 822).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_0 : (((chunkList 10 62 [2, 4, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_1 : (((chunkList 10 62 [2, 4, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_2 : (((chunkList 10 62 [2, 4, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_3 : (((chunkList 10 62 [2, 4, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_4 : (((chunkList 10 62 [2, 4, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_5 : (((chunkList 10 62 [2, 4, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_6 : (((chunkList 10 62 [2, 4, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_7 : (((chunkList 10 62 [2, 4, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_8 : (((chunkList 10 62 [2, 4, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_9 : (((chunkList 10 62 [2, 4, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_10 : (((chunkList 10 62 [2, 4, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_11 : (((chunkList 10 62 [2, 4, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_12 : (((chunkList 10 62 [2, 4, 0, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_13 : (((chunkList 10 62 [2, 4, 0, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_14 : (((chunkList 10 62 [2, 4, 0, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_15 : (((chunkList 10 62 [2, 4, 0, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_16 : (((chunkList 10 62 [2, 4, 0, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_17 : (((chunkList 10 62 [2, 4, 0, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_18 : (((chunkList 10 62 [2, 4, 0, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_19 : (((chunkList 10 62 [2, 4, 0, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_20 : (((chunkList 10 62 [2, 4, 0, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_21 : (((chunkList 10 62 [2, 4, 0, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_22 : (((chunkList 10 62 [2, 4, 0, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_23 : (((chunkList 10 62 [2, 4, 0, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_24 : (((chunkList 10 62 [2, 4, 0, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_25 : (((chunkList 10 62 [2, 4, 0, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_26 : (((chunkList 10 62 [2, 4, 0, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_27 : (((chunkList 10 62 [2, 4, 0, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_28 : (((chunkList 10 62 [2, 4, 0, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_29 : (((chunkList 10 62 [2, 4, 0, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_30 : (((chunkList 10 62 [2, 4, 0, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_31 : (((chunkList 10 62 [2, 4, 0, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_32 : (((chunkList 10 62 [2, 4, 0, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_33 : (((chunkList 10 62 [2, 4, 0, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_34 : (((chunkList 10 62 [2, 4, 0, 1]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_35 : (((chunkList 10 62 [2, 4, 0, 1]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_36 : (((chunkList 10 62 [2, 4, 0, 1]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_37 : (((chunkList 10 62 [2, 4, 0, 1]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_38 : (((chunkList 10 62 [2, 4, 0, 1]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_39 : (((chunkList 10 62 [2, 4, 0, 1]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_40 : (((chunkList 10 62 [2, 4, 0, 1]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_41 : (((chunkList 10 62 [2, 4, 0, 1]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_42 : (((chunkList 10 62 [2, 4, 0, 1]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_43 : (((chunkList 10 62 [2, 4, 0, 1]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_44 : (((chunkList 10 62 [2, 4, 0, 1]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_45 : (((chunkList 10 62 [2, 4, 0, 1]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839_46 : (((chunkList 10 62 [2, 4, 0, 1]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_839 : (((permsInBallAux 4 0 62 (List.range 10)).drop 839).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 839).take 1 = [[2, 4, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 47 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_839_0
    · exact ball11_pre_839_1
    · exact ball11_pre_839_2
    · exact ball11_pre_839_3
    · exact ball11_pre_839_4
    · exact ball11_pre_839_5
    · exact ball11_pre_839_6
    · exact ball11_pre_839_7
    · exact ball11_pre_839_8
    · exact ball11_pre_839_9
    · exact ball11_pre_839_10
    · exact ball11_pre_839_11
    · exact ball11_pre_839_12
    · exact ball11_pre_839_13
    · exact ball11_pre_839_14
    · exact ball11_pre_839_15
    · exact ball11_pre_839_16
    · exact ball11_pre_839_17
    · exact ball11_pre_839_18
    · exact ball11_pre_839_19
    · exact ball11_pre_839_20
    · exact ball11_pre_839_21
    · exact ball11_pre_839_22
    · exact ball11_pre_839_23
    · exact ball11_pre_839_24
    · exact ball11_pre_839_25
    · exact ball11_pre_839_26
    · exact ball11_pre_839_27
    · exact ball11_pre_839_28
    · exact ball11_pre_839_29
    · exact ball11_pre_839_30
    · exact ball11_pre_839_31
    · exact ball11_pre_839_32
    · exact ball11_pre_839_33
    · exact ball11_pre_839_34
    · exact ball11_pre_839_35
    · exact ball11_pre_839_36
    · exact ball11_pre_839_37
    · exact ball11_pre_839_38
    · exact ball11_pre_839_39
    · exact ball11_pre_839_40
    · exact ball11_pre_839_41
    · exact ball11_pre_839_42
    · exact ball11_pre_839_43
    · exact ball11_pre_839_44
    · exact ball11_pre_839_45
    · exact ball11_pre_839_46
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_870 : (((permsInBallAux 4 0 62 (List.range 10)).drop 870).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_888 : (((permsInBallAux 4 0 62 (List.range 10)).drop 888).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_911 : (((permsInBallAux 4 0 62 (List.range 10)).drop 911).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_948 : (((permsInBallAux 4 0 62 (List.range 10)).drop 948).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_978 : (((permsInBallAux 4 0 62 (List.range 10)).drop 978).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1022 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1022).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_0 : (((chunkList 10 62 [3, 1, 0, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_1 : (((chunkList 10 62 [3, 1, 0, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_2 : (((chunkList 10 62 [3, 1, 0, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_3 : (((chunkList 10 62 [3, 1, 0, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_4 : (((chunkList 10 62 [3, 1, 0, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_5 : (((chunkList 10 62 [3, 1, 0, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_6 : (((chunkList 10 62 [3, 1, 0, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_7 : (((chunkList 10 62 [3, 1, 0, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_8 : (((chunkList 10 62 [3, 1, 0, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_9 : (((chunkList 10 62 [3, 1, 0, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_10 : (((chunkList 10 62 [3, 1, 0, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_11 : (((chunkList 10 62 [3, 1, 0, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_12 : (((chunkList 10 62 [3, 1, 0, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_13 : (((chunkList 10 62 [3, 1, 0, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_14 : (((chunkList 10 62 [3, 1, 0, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_15 : (((chunkList 10 62 [3, 1, 0, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_16 : (((chunkList 10 62 [3, 1, 0, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_17 : (((chunkList 10 62 [3, 1, 0, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_18 : (((chunkList 10 62 [3, 1, 0, 5]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_19 : (((chunkList 10 62 [3, 1, 0, 5]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_20 : (((chunkList 10 62 [3, 1, 0, 5]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_21 : (((chunkList 10 62 [3, 1, 0, 5]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_22 : (((chunkList 10 62 [3, 1, 0, 5]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_23 : (((chunkList 10 62 [3, 1, 0, 5]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_24 : (((chunkList 10 62 [3, 1, 0, 5]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_25 : (((chunkList 10 62 [3, 1, 0, 5]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_26 : (((chunkList 10 62 [3, 1, 0, 5]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_27 : (((chunkList 10 62 [3, 1, 0, 5]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_28 : (((chunkList 10 62 [3, 1, 0, 5]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_29 : (((chunkList 10 62 [3, 1, 0, 5]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_30 : (((chunkList 10 62 [3, 1, 0, 5]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_31 : (((chunkList 10 62 [3, 1, 0, 5]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_32 : (((chunkList 10 62 [3, 1, 0, 5]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_33 : (((chunkList 10 62 [3, 1, 0, 5]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053_34 : (((chunkList 10 62 [3, 1, 0, 5]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1053 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1053).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1053).take 1 = [[3, 1, 0, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 35 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1053_0
    · exact ball11_pre_1053_1
    · exact ball11_pre_1053_2
    · exact ball11_pre_1053_3
    · exact ball11_pre_1053_4
    · exact ball11_pre_1053_5
    · exact ball11_pre_1053_6
    · exact ball11_pre_1053_7
    · exact ball11_pre_1053_8
    · exact ball11_pre_1053_9
    · exact ball11_pre_1053_10
    · exact ball11_pre_1053_11
    · exact ball11_pre_1053_12
    · exact ball11_pre_1053_13
    · exact ball11_pre_1053_14
    · exact ball11_pre_1053_15
    · exact ball11_pre_1053_16
    · exact ball11_pre_1053_17
    · exact ball11_pre_1053_18
    · exact ball11_pre_1053_19
    · exact ball11_pre_1053_20
    · exact ball11_pre_1053_21
    · exact ball11_pre_1053_22
    · exact ball11_pre_1053_23
    · exact ball11_pre_1053_24
    · exact ball11_pre_1053_25
    · exact ball11_pre_1053_26
    · exact ball11_pre_1053_27
    · exact ball11_pre_1053_28
    · exact ball11_pre_1053_29
    · exact ball11_pre_1053_30
    · exact ball11_pre_1053_31
    · exact ball11_pre_1053_32
    · exact ball11_pre_1053_33
    · exact ball11_pre_1053_34
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1082 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1082).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1090 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1090).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1117_0 : (((chunkList 10 62 [3, 2, 4, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1117_1 : (((chunkList 10 62 [3, 2, 4, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1117_2 : (((chunkList 10 62 [3, 2, 4, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1117_3 : (((chunkList 10 62 [3, 2, 4, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1117 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1117).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1117).take 1 = [[3, 2, 4, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1117_0
    · exact ball11_pre_1117_1
    · exact ball11_pre_1117_2
    · exact ball11_pre_1117_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1139 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1139).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1181 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1181).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_0 : (((chunkList 10 62 [3, 5, 1, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_1 : (((chunkList 10 62 [3, 5, 1, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_2 : (((chunkList 10 62 [3, 5, 1, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_3 : (((chunkList 10 62 [3, 5, 1, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_4 : (((chunkList 10 62 [3, 5, 1, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_5 : (((chunkList 10 62 [3, 5, 1, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_6 : (((chunkList 10 62 [3, 5, 1, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197_7 : (((chunkList 10 62 [3, 5, 1, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1197 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1197).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1197).take 1 = [[3, 5, 1, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1197_0
    · exact ball11_pre_1197_1
    · exact ball11_pre_1197_2
    · exact ball11_pre_1197_3
    · exact ball11_pre_1197_4
    · exact ball11_pre_1197_5
    · exact ball11_pre_1197_6
    · exact ball11_pre_1197_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1218 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1218).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1250 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1250).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1277 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1277).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1292_0 : (((chunkList 10 62 [4, 0, 1, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1292_1 : (((chunkList 10 62 [4, 0, 1, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1292_2 : (((chunkList 10 62 [4, 0, 1, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1292 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1292).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1292).take 1 = [[4, 0, 1, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1292_0
    · exact ball11_pre_1292_1
    · exact ball11_pre_1292_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_0 : (((chunkList 10 62 [4, 0, 3, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_1 : (((chunkList 10 62 [4, 0, 3, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_2 : (((chunkList 10 62 [4, 0, 3, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_3 : (((chunkList 10 62 [4, 0, 3, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_4 : (((chunkList 10 62 [4, 0, 3, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_5 : (((chunkList 10 62 [4, 0, 3, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_6 : (((chunkList 10 62 [4, 0, 3, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_7 : (((chunkList 10 62 [4, 0, 3, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_8 : (((chunkList 10 62 [4, 0, 3, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_9 : (((chunkList 10 62 [4, 0, 3, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_10 : (((chunkList 10 62 [4, 0, 3, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_11 : (((chunkList 10 62 [4, 0, 3, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_12 : (((chunkList 10 62 [4, 0, 3, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_13 : (((chunkList 10 62 [4, 0, 3, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_14 : (((chunkList 10 62 [4, 0, 3, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_15 : (((chunkList 10 62 [4, 0, 3, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_16 : (((chunkList 10 62 [4, 0, 3, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_17 : (((chunkList 10 62 [4, 0, 3, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_18 : (((chunkList 10 62 [4, 0, 3, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_19 : (((chunkList 10 62 [4, 0, 3, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_20 : (((chunkList 10 62 [4, 0, 3, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_21 : (((chunkList 10 62 [4, 0, 3, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_22 : (((chunkList 10 62 [4, 0, 3, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_23 : (((chunkList 10 62 [4, 0, 3, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_24 : (((chunkList 10 62 [4, 0, 3, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_25 : (((chunkList 10 62 [4, 0, 3, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_26 : (((chunkList 10 62 [4, 0, 3, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_27 : (((chunkList 10 62 [4, 0, 3, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_28 : (((chunkList 10 62 [4, 0, 3, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_29 : (((chunkList 10 62 [4, 0, 3, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_30 : (((chunkList 10 62 [4, 0, 3, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_31 : (((chunkList 10 62 [4, 0, 3, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_32 : (((chunkList 10 62 [4, 0, 3, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301_33 : (((chunkList 10 62 [4, 0, 3, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1301 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1301).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1301).take 1 = [[4, 0, 3, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 34 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1301_0
    · exact ball11_pre_1301_1
    · exact ball11_pre_1301_2
    · exact ball11_pre_1301_3
    · exact ball11_pre_1301_4
    · exact ball11_pre_1301_5
    · exact ball11_pre_1301_6
    · exact ball11_pre_1301_7
    · exact ball11_pre_1301_8
    · exact ball11_pre_1301_9
    · exact ball11_pre_1301_10
    · exact ball11_pre_1301_11
    · exact ball11_pre_1301_12
    · exact ball11_pre_1301_13
    · exact ball11_pre_1301_14
    · exact ball11_pre_1301_15
    · exact ball11_pre_1301_16
    · exact ball11_pre_1301_17
    · exact ball11_pre_1301_18
    · exact ball11_pre_1301_19
    · exact ball11_pre_1301_20
    · exact ball11_pre_1301_21
    · exact ball11_pre_1301_22
    · exact ball11_pre_1301_23
    · exact ball11_pre_1301_24
    · exact ball11_pre_1301_25
    · exact ball11_pre_1301_26
    · exact ball11_pre_1301_27
    · exact ball11_pre_1301_28
    · exact ball11_pre_1301_29
    · exact ball11_pre_1301_30
    · exact ball11_pre_1301_31
    · exact ball11_pre_1301_32
    · exact ball11_pre_1301_33
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_0 : (((chunkList 10 62 [4, 0, 5, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_1 : (((chunkList 10 62 [4, 0, 5, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_2 : (((chunkList 10 62 [4, 0, 5, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_3 : (((chunkList 10 62 [4, 0, 5, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_4 : (((chunkList 10 62 [4, 0, 5, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_5 : (((chunkList 10 62 [4, 0, 5, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_6 : (((chunkList 10 62 [4, 0, 5, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_7 : (((chunkList 10 62 [4, 0, 5, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_8 : (((chunkList 10 62 [4, 0, 5, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_9 : (((chunkList 10 62 [4, 0, 5, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309_10 : (((chunkList 10 62 [4, 0, 5, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1309 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1309).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1309).take 1 = [[4, 0, 5, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1309_0
    · exact ball11_pre_1309_1
    · exact ball11_pre_1309_2
    · exact ball11_pre_1309_3
    · exact ball11_pre_1309_4
    · exact ball11_pre_1309_5
    · exact ball11_pre_1309_6
    · exact ball11_pre_1309_7
    · exact ball11_pre_1309_8
    · exact ball11_pre_1309_9
    · exact ball11_pre_1309_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1328 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1328).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1381 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1381).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1424 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1424).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1436 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1436).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1459 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1459).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1473_0 : (((chunkList 10 62 [4, 5, 2, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1473_1 : (((chunkList 10 62 [4, 5, 2, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1473 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1473).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1473).take 1 = [[4, 5, 2, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1473_0
    · exact ball11_pre_1473_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1495 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1495).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1520 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1520).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_0 : (((chunkList 10 62 [5, 0, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_1 : (((chunkList 10 62 [5, 0, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_2 : (((chunkList 10 62 [5, 0, 1, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_3 : (((chunkList 10 62 [5, 0, 1, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_4 : (((chunkList 10 62 [5, 0, 1, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_5 : (((chunkList 10 62 [5, 0, 1, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_6 : (((chunkList 10 62 [5, 0, 1, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_7 : (((chunkList 10 62 [5, 0, 1, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_8 : (((chunkList 10 62 [5, 0, 1, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_9 : (((chunkList 10 62 [5, 0, 1, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_10 : (((chunkList 10 62 [5, 0, 1, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_11 : (((chunkList 10 62 [5, 0, 1, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_12 : (((chunkList 10 62 [5, 0, 1, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_13 : (((chunkList 10 62 [5, 0, 1, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_14 : (((chunkList 10 62 [5, 0, 1, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538_15 : (((chunkList 10 62 [5, 0, 1, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1538 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1538).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1538).take 1 = [[5, 0, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 16 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1538_0
    · exact ball11_pre_1538_1
    · exact ball11_pre_1538_2
    · exact ball11_pre_1538_3
    · exact ball11_pre_1538_4
    · exact ball11_pre_1538_5
    · exact ball11_pre_1538_6
    · exact ball11_pre_1538_7
    · exact ball11_pre_1538_8
    · exact ball11_pre_1538_9
    · exact ball11_pre_1538_10
    · exact ball11_pre_1538_11
    · exact ball11_pre_1538_12
    · exact ball11_pre_1538_13
    · exact ball11_pre_1538_14
    · exact ball11_pre_1538_15
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1540_0 : (((chunkList 10 62 [5, 0, 1, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1540_1 : (((chunkList 10 62 [5, 0, 1, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1540 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1540).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1540).take 1 = [[5, 0, 1, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1540_0
    · exact ball11_pre_1540_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1563 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1563).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1603 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1603).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1641 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1641).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1676 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1676).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678_0 : (((chunkList 10 62 [5, 4, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678_1 : (((chunkList 10 62 [5, 4, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678_2 : (((chunkList 10 62 [5, 4, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678_3 : (((chunkList 10 62 [5, 4, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678_4 : (((chunkList 10 62 [5, 4, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1678 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1678).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1678).take 1 = [[5, 4, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1678_0
    · exact ball11_pre_1678_1
    · exact ball11_pre_1678_2
    · exact ball11_pre_1678_3
    · exact ball11_pre_1678_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1709 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1709).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_0 : (((chunkList 10 62 [6, 0, 1, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_1 : (((chunkList 10 62 [6, 0, 1, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_2 : (((chunkList 10 62 [6, 0, 1, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_3 : (((chunkList 10 62 [6, 0, 1, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_4 : (((chunkList 10 62 [6, 0, 1, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_5 : (((chunkList 10 62 [6, 0, 1, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_6 : (((chunkList 10 62 [6, 0, 1, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_7 : (((chunkList 10 62 [6, 0, 1, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_8 : (((chunkList 10 62 [6, 0, 1, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_9 : (((chunkList 10 62 [6, 0, 1, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_10 : (((chunkList 10 62 [6, 0, 1, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_11 : (((chunkList 10 62 [6, 0, 1, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729_12 : (((chunkList 10 62 [6, 0, 1, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1729 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1729).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1729).take 1 = [[6, 0, 1, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 13 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1729_0
    · exact ball11_pre_1729_1
    · exact ball11_pre_1729_2
    · exact ball11_pre_1729_3
    · exact ball11_pre_1729_4
    · exact ball11_pre_1729_5
    · exact ball11_pre_1729_6
    · exact ball11_pre_1729_7
    · exact ball11_pre_1729_8
    · exact ball11_pre_1729_9
    · exact ball11_pre_1729_10
    · exact ball11_pre_1729_11
    · exact ball11_pre_1729_12
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735_0 : (((chunkList 10 62 [6, 0, 2, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735_1 : (((chunkList 10 62 [6, 0, 2, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735_2 : (((chunkList 10 62 [6, 0, 2, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735_3 : (((chunkList 10 62 [6, 0, 2, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735_4 : (((chunkList 10 62 [6, 0, 2, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1735 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1735).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1735).take 1 = [[6, 0, 2, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1735_0
    · exact ball11_pre_1735_1
    · exact ball11_pre_1735_2
    · exact ball11_pre_1735_3
    · exact ball11_pre_1735_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1744 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1744).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1783 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1783).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1797 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1797).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1820 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1820).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1847 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1847).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1871 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1871).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1903 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1903).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1929 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1929).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1953 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1953).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

end ToeplitzPerm
