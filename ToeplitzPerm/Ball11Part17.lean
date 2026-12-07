import ToeplitzPerm.SmallCasesExt11

/-! In-kernel Ryser checks for `n = 11` (Δ-ball `2Δ ≤ 62`, length-4 prefixes, file 17 of 24).
Chunks with more than 8 permutations are split into sub-blocks. Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_27 : (((permsInBallAux 4 0 62 (List.range 10)).drop 27).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_0 : (((chunkList 10 62 [0, 1, 7, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_1 : (((chunkList 10 62 [0, 1, 7, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_2 : (((chunkList 10 62 [0, 1, 7, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_3 : (((chunkList 10 62 [0, 1, 7, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_4 : (((chunkList 10 62 [0, 1, 7, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_5 : (((chunkList 10 62 [0, 1, 7, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_6 : (((chunkList 10 62 [0, 1, 7, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_7 : (((chunkList 10 62 [0, 1, 7, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_8 : (((chunkList 10 62 [0, 1, 7, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_9 : (((chunkList 10 62 [0, 1, 7, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_10 : (((chunkList 10 62 [0, 1, 7, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_11 : (((chunkList 10 62 [0, 1, 7, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_12 : (((chunkList 10 62 [0, 1, 7, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_13 : (((chunkList 10 62 [0, 1, 7, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_14 : (((chunkList 10 62 [0, 1, 7, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37_15 : (((chunkList 10 62 [0, 1, 7, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_37 : (((permsInBallAux 4 0 62 (List.range 10)).drop 37).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 37).take 1 = [[0, 1, 7, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 16 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_37_0
    · exact ball11_pre_37_1
    · exact ball11_pre_37_2
    · exact ball11_pre_37_3
    · exact ball11_pre_37_4
    · exact ball11_pre_37_5
    · exact ball11_pre_37_6
    · exact ball11_pre_37_7
    · exact ball11_pre_37_8
    · exact ball11_pre_37_9
    · exact ball11_pre_37_10
    · exact ball11_pre_37_11
    · exact ball11_pre_37_12
    · exact ball11_pre_37_13
    · exact ball11_pre_37_14
    · exact ball11_pre_37_15
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_0 : (((chunkList 10 62 [0, 2, 7, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_1 : (((chunkList 10 62 [0, 2, 7, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_2 : (((chunkList 10 62 [0, 2, 7, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_3 : (((chunkList 10 62 [0, 2, 7, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_4 : (((chunkList 10 62 [0, 2, 7, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_5 : (((chunkList 10 62 [0, 2, 7, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_6 : (((chunkList 10 62 [0, 2, 7, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_7 : (((chunkList 10 62 [0, 2, 7, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90_8 : (((chunkList 10 62 [0, 2, 7, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_90 : (((permsInBallAux 4 0 62 (List.range 10)).drop 90).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 90).take 1 = [[0, 2, 7, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 9 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_90_0
    · exact ball11_pre_90_1
    · exact ball11_pre_90_2
    · exact ball11_pre_90_3
    · exact ball11_pre_90_4
    · exact ball11_pre_90_5
    · exact ball11_pre_90_6
    · exact ball11_pre_90_7
    · exact ball11_pre_90_8
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_140 : (((permsInBallAux 4 0 62 (List.range 10)).drop 140).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_149 : (((permsInBallAux 4 0 62 (List.range 10)).drop 149).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_205 : (((permsInBallAux 4 0 62 (List.range 10)).drop 205).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_0 : (((chunkList 10 62 [0, 5, 1, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_1 : (((chunkList 10 62 [0, 5, 1, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_2 : (((chunkList 10 62 [0, 5, 1, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_3 : (((chunkList 10 62 [0, 5, 1, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_4 : (((chunkList 10 62 [0, 5, 1, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_5 : (((chunkList 10 62 [0, 5, 1, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_6 : (((chunkList 10 62 [0, 5, 1, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_7 : (((chunkList 10 62 [0, 5, 1, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_8 : (((chunkList 10 62 [0, 5, 1, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_9 : (((chunkList 10 62 [0, 5, 1, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_10 : (((chunkList 10 62 [0, 5, 1, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_11 : (((chunkList 10 62 [0, 5, 1, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_12 : (((chunkList 10 62 [0, 5, 1, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_13 : (((chunkList 10 62 [0, 5, 1, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_14 : (((chunkList 10 62 [0, 5, 1, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_15 : (((chunkList 10 62 [0, 5, 1, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_16 : (((chunkList 10 62 [0, 5, 1, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_17 : (((chunkList 10 62 [0, 5, 1, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_18 : (((chunkList 10 62 [0, 5, 1, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_19 : (((chunkList 10 62 [0, 5, 1, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_20 : (((chunkList 10 62 [0, 5, 1, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_21 : (((chunkList 10 62 [0, 5, 1, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_22 : (((chunkList 10 62 [0, 5, 1, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_23 : (((chunkList 10 62 [0, 5, 1, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_24 : (((chunkList 10 62 [0, 5, 1, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_25 : (((chunkList 10 62 [0, 5, 1, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_26 : (((chunkList 10 62 [0, 5, 1, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_27 : (((chunkList 10 62 [0, 5, 1, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_28 : (((chunkList 10 62 [0, 5, 1, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_29 : (((chunkList 10 62 [0, 5, 1, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_30 : (((chunkList 10 62 [0, 5, 1, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_31 : (((chunkList 10 62 [0, 5, 1, 3]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_32 : (((chunkList 10 62 [0, 5, 1, 3]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_33 : (((chunkList 10 62 [0, 5, 1, 3]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210_34 : (((chunkList 10 62 [0, 5, 1, 3]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_210 : (((permsInBallAux 4 0 62 (List.range 10)).drop 210).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 210).take 1 = [[0, 5, 1, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 35 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_210_0
    · exact ball11_pre_210_1
    · exact ball11_pre_210_2
    · exact ball11_pre_210_3
    · exact ball11_pre_210_4
    · exact ball11_pre_210_5
    · exact ball11_pre_210_6
    · exact ball11_pre_210_7
    · exact ball11_pre_210_8
    · exact ball11_pre_210_9
    · exact ball11_pre_210_10
    · exact ball11_pre_210_11
    · exact ball11_pre_210_12
    · exact ball11_pre_210_13
    · exact ball11_pre_210_14
    · exact ball11_pre_210_15
    · exact ball11_pre_210_16
    · exact ball11_pre_210_17
    · exact ball11_pre_210_18
    · exact ball11_pre_210_19
    · exact ball11_pre_210_20
    · exact ball11_pre_210_21
    · exact ball11_pre_210_22
    · exact ball11_pre_210_23
    · exact ball11_pre_210_24
    · exact ball11_pre_210_25
    · exact ball11_pre_210_26
    · exact ball11_pre_210_27
    · exact ball11_pre_210_28
    · exact ball11_pre_210_29
    · exact ball11_pre_210_30
    · exact ball11_pre_210_31
    · exact ball11_pre_210_32
    · exact ball11_pre_210_33
    · exact ball11_pre_210_34
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_257_0 : (((chunkList 10 62 [0, 6, 1, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_257_1 : (((chunkList 10 62 [0, 6, 1, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_257 : (((permsInBallAux 4 0 62 (List.range 10)).drop 257).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 257).take 1 = [[0, 6, 1, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_257_0
    · exact ball11_pre_257_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_266 : (((permsInBallAux 4 0 62 (List.range 10)).drop 266).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_277 : (((permsInBallAux 4 0 62 (List.range 10)).drop 277).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_318 : (((permsInBallAux 4 0 62 (List.range 10)).drop 318).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_348 : (((permsInBallAux 4 0 62 (List.range 10)).drop 348).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_0 : (((chunkList 10 62 [1, 0, 3, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_1 : (((chunkList 10 62 [1, 0, 3, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_2 : (((chunkList 10 62 [1, 0, 3, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_3 : (((chunkList 10 62 [1, 0, 3, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_4 : (((chunkList 10 62 [1, 0, 3, 8]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_5 : (((chunkList 10 62 [1, 0, 3, 8]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_6 : (((chunkList 10 62 [1, 0, 3, 8]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_7 : (((chunkList 10 62 [1, 0, 3, 8]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_8 : (((chunkList 10 62 [1, 0, 3, 8]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_9 : (((chunkList 10 62 [1, 0, 3, 8]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_10 : (((chunkList 10 62 [1, 0, 3, 8]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_11 : (((chunkList 10 62 [1, 0, 3, 8]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_12 : (((chunkList 10 62 [1, 0, 3, 8]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_13 : (((chunkList 10 62 [1, 0, 3, 8]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_14 : (((chunkList 10 62 [1, 0, 3, 8]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_15 : (((chunkList 10 62 [1, 0, 3, 8]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_16 : (((chunkList 10 62 [1, 0, 3, 8]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_17 : (((chunkList 10 62 [1, 0, 3, 8]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_18 : (((chunkList 10 62 [1, 0, 3, 8]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363_19 : (((chunkList 10 62 [1, 0, 3, 8]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_363 : (((permsInBallAux 4 0 62 (List.range 10)).drop 363).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 363).take 1 = [[1, 0, 3, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 20 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_363_0
    · exact ball11_pre_363_1
    · exact ball11_pre_363_2
    · exact ball11_pre_363_3
    · exact ball11_pre_363_4
    · exact ball11_pre_363_5
    · exact ball11_pre_363_6
    · exact ball11_pre_363_7
    · exact ball11_pre_363_8
    · exact ball11_pre_363_9
    · exact ball11_pre_363_10
    · exact ball11_pre_363_11
    · exact ball11_pre_363_12
    · exact ball11_pre_363_13
    · exact ball11_pre_363_14
    · exact ball11_pre_363_15
    · exact ball11_pre_363_16
    · exact ball11_pre_363_17
    · exact ball11_pre_363_18
    · exact ball11_pre_363_19
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_0 : (((chunkList 10 62 [1, 2, 4, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_1 : (((chunkList 10 62 [1, 2, 4, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_2 : (((chunkList 10 62 [1, 2, 4, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_3 : (((chunkList 10 62 [1, 2, 4, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_4 : (((chunkList 10 62 [1, 2, 4, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_5 : (((chunkList 10 62 [1, 2, 4, 6]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_6 : (((chunkList 10 62 [1, 2, 4, 6]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_7 : (((chunkList 10 62 [1, 2, 4, 6]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_8 : (((chunkList 10 62 [1, 2, 4, 6]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_9 : (((chunkList 10 62 [1, 2, 4, 6]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_10 : (((chunkList 10 62 [1, 2, 4, 6]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420_11 : (((chunkList 10 62 [1, 2, 4, 6]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_420 : (((permsInBallAux 4 0 62 (List.range 10)).drop 420).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 420).take 1 = [[1, 2, 4, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 12 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_420_0
    · exact ball11_pre_420_1
    · exact ball11_pre_420_2
    · exact ball11_pre_420_3
    · exact ball11_pre_420_4
    · exact ball11_pre_420_5
    · exact ball11_pre_420_6
    · exact ball11_pre_420_7
    · exact ball11_pre_420_8
    · exact ball11_pre_420_9
    · exact ball11_pre_420_10
    · exact ball11_pre_420_11
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_0 : (((chunkList 10 62 [1, 2, 4, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_1 : (((chunkList 10 62 [1, 2, 4, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_2 : (((chunkList 10 62 [1, 2, 4, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_3 : (((chunkList 10 62 [1, 2, 4, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_4 : (((chunkList 10 62 [1, 2, 4, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_5 : (((chunkList 10 62 [1, 2, 4, 7]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421_6 : (((chunkList 10 62 [1, 2, 4, 7]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_421 : (((permsInBallAux 4 0 62 (List.range 10)).drop 421).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 421).take 1 = [[1, 2, 4, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 7 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_421_0
    · exact ball11_pre_421_1
    · exact ball11_pre_421_2
    · exact ball11_pre_421_3
    · exact ball11_pre_421_4
    · exact ball11_pre_421_5
    · exact ball11_pre_421_6
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_0 : (((chunkList 10 62 [1, 2, 5, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_1 : (((chunkList 10 62 [1, 2, 5, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_2 : (((chunkList 10 62 [1, 2, 5, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_3 : (((chunkList 10 62 [1, 2, 5, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_4 : (((chunkList 10 62 [1, 2, 5, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_5 : (((chunkList 10 62 [1, 2, 5, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_6 : (((chunkList 10 62 [1, 2, 5, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_7 : (((chunkList 10 62 [1, 2, 5, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_8 : (((chunkList 10 62 [1, 2, 5, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_9 : (((chunkList 10 62 [1, 2, 5, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_10 : (((chunkList 10 62 [1, 2, 5, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_11 : (((chunkList 10 62 [1, 2, 5, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_12 : (((chunkList 10 62 [1, 2, 5, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_13 : (((chunkList 10 62 [1, 2, 5, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_14 : (((chunkList 10 62 [1, 2, 5, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_15 : (((chunkList 10 62 [1, 2, 5, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_16 : (((chunkList 10 62 [1, 2, 5, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_17 : (((chunkList 10 62 [1, 2, 5, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_18 : (((chunkList 10 62 [1, 2, 5, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_19 : (((chunkList 10 62 [1, 2, 5, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_20 : (((chunkList 10 62 [1, 2, 5, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_21 : (((chunkList 10 62 [1, 2, 5, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_22 : (((chunkList 10 62 [1, 2, 5, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_23 : (((chunkList 10 62 [1, 2, 5, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_24 : (((chunkList 10 62 [1, 2, 5, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_25 : (((chunkList 10 62 [1, 2, 5, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_26 : (((chunkList 10 62 [1, 2, 5, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_27 : (((chunkList 10 62 [1, 2, 5, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_28 : (((chunkList 10 62 [1, 2, 5, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_29 : (((chunkList 10 62 [1, 2, 5, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_30 : (((chunkList 10 62 [1, 2, 5, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_31 : (((chunkList 10 62 [1, 2, 5, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_32 : (((chunkList 10 62 [1, 2, 5, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_33 : (((chunkList 10 62 [1, 2, 5, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_34 : (((chunkList 10 62 [1, 2, 5, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_35 : (((chunkList 10 62 [1, 2, 5, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_36 : (((chunkList 10 62 [1, 2, 5, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_37 : (((chunkList 10 62 [1, 2, 5, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_38 : (((chunkList 10 62 [1, 2, 5, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_39 : (((chunkList 10 62 [1, 2, 5, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_40 : (((chunkList 10 62 [1, 2, 5, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424_41 : (((chunkList 10 62 [1, 2, 5, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_424 : (((permsInBallAux 4 0 62 (List.range 10)).drop 424).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 424).take 1 = [[1, 2, 5, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 42 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_424_0
    · exact ball11_pre_424_1
    · exact ball11_pre_424_2
    · exact ball11_pre_424_3
    · exact ball11_pre_424_4
    · exact ball11_pre_424_5
    · exact ball11_pre_424_6
    · exact ball11_pre_424_7
    · exact ball11_pre_424_8
    · exact ball11_pre_424_9
    · exact ball11_pre_424_10
    · exact ball11_pre_424_11
    · exact ball11_pre_424_12
    · exact ball11_pre_424_13
    · exact ball11_pre_424_14
    · exact ball11_pre_424_15
    · exact ball11_pre_424_16
    · exact ball11_pre_424_17
    · exact ball11_pre_424_18
    · exact ball11_pre_424_19
    · exact ball11_pre_424_20
    · exact ball11_pre_424_21
    · exact ball11_pre_424_22
    · exact ball11_pre_424_23
    · exact ball11_pre_424_24
    · exact ball11_pre_424_25
    · exact ball11_pre_424_26
    · exact ball11_pre_424_27
    · exact ball11_pre_424_28
    · exact ball11_pre_424_29
    · exact ball11_pre_424_30
    · exact ball11_pre_424_31
    · exact ball11_pre_424_32
    · exact ball11_pre_424_33
    · exact ball11_pre_424_34
    · exact ball11_pre_424_35
    · exact ball11_pre_424_36
    · exact ball11_pre_424_37
    · exact ball11_pre_424_38
    · exact ball11_pre_424_39
    · exact ball11_pre_424_40
    · exact ball11_pre_424_41
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_475 : (((permsInBallAux 4 0 62 (List.range 10)).drop 475).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_511 : (((permsInBallAux 4 0 62 (List.range 10)).drop 511).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_538 : (((permsInBallAux 4 0 62 (List.range 10)).drop 538).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_564_0 : (((chunkList 10 62 [1, 5, 2, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_564_1 : (((chunkList 10 62 [1, 5, 2, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_564_2 : (((chunkList 10 62 [1, 5, 2, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_564_3 : (((chunkList 10 62 [1, 5, 2, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_564 : (((permsInBallAux 4 0 62 (List.range 10)).drop 564).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 564).take 1 = [[1, 5, 2, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_564_0
    · exact ball11_pre_564_1
    · exact ball11_pre_564_2
    · exact ball11_pre_564_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_586 : (((permsInBallAux 4 0 62 (List.range 10)).drop 586).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_628 : (((permsInBallAux 4 0 62 (List.range 10)).drop 628).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_662 : (((permsInBallAux 4 0 62 (List.range 10)).drop 662).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_0 : (((chunkList 10 62 [2, 0, 5, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_1 : (((chunkList 10 62 [2, 0, 5, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_2 : (((chunkList 10 62 [2, 0, 5, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_3 : (((chunkList 10 62 [2, 0, 5, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_4 : (((chunkList 10 62 [2, 0, 5, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_5 : (((chunkList 10 62 [2, 0, 5, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_6 : (((chunkList 10 62 [2, 0, 5, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_7 : (((chunkList 10 62 [2, 0, 5, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_8 : (((chunkList 10 62 [2, 0, 5, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_9 : (((chunkList 10 62 [2, 0, 5, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_10 : (((chunkList 10 62 [2, 0, 5, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_11 : (((chunkList 10 62 [2, 0, 5, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_12 : (((chunkList 10 62 [2, 0, 5, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_13 : (((chunkList 10 62 [2, 0, 5, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_14 : (((chunkList 10 62 [2, 0, 5, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_15 : (((chunkList 10 62 [2, 0, 5, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_16 : (((chunkList 10 62 [2, 0, 5, 4]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_17 : (((chunkList 10 62 [2, 0, 5, 4]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_18 : (((chunkList 10 62 [2, 0, 5, 4]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_19 : (((chunkList 10 62 [2, 0, 5, 4]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709_20 : (((chunkList 10 62 [2, 0, 5, 4]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_709 : (((permsInBallAux 4 0 62 (List.range 10)).drop 709).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 709).take 1 = [[2, 0, 5, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 21 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_709_0
    · exact ball11_pre_709_1
    · exact ball11_pre_709_2
    · exact ball11_pre_709_3
    · exact ball11_pre_709_4
    · exact ball11_pre_709_5
    · exact ball11_pre_709_6
    · exact ball11_pre_709_7
    · exact ball11_pre_709_8
    · exact ball11_pre_709_9
    · exact ball11_pre_709_10
    · exact ball11_pre_709_11
    · exact ball11_pre_709_12
    · exact ball11_pre_709_13
    · exact ball11_pre_709_14
    · exact ball11_pre_709_15
    · exact ball11_pre_709_16
    · exact ball11_pre_709_17
    · exact ball11_pre_709_18
    · exact ball11_pre_709_19
    · exact ball11_pre_709_20
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711_0 : (((chunkList 10 62 [2, 0, 5, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711_1 : (((chunkList 10 62 [2, 0, 5, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711_2 : (((chunkList 10 62 [2, 0, 5, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711_3 : (((chunkList 10 62 [2, 0, 5, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711_4 : (((chunkList 10 62 [2, 0, 5, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_711 : (((permsInBallAux 4 0 62 (List.range 10)).drop 711).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 711).take 1 = [[2, 0, 5, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_711_0
    · exact ball11_pre_711_1
    · exact ball11_pre_711_2
    · exact ball11_pre_711_3
    · exact ball11_pre_711_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_720 : (((permsInBallAux 4 0 62 (List.range 10)).drop 720).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_0 : (((chunkList 10 62 [2, 1, 4, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_1 : (((chunkList 10 62 [2, 1, 4, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_2 : (((chunkList 10 62 [2, 1, 4, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_3 : (((chunkList 10 62 [2, 1, 4, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_4 : (((chunkList 10 62 [2, 1, 4, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_5 : (((chunkList 10 62 [2, 1, 4, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_6 : (((chunkList 10 62 [2, 1, 4, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_7 : (((chunkList 10 62 [2, 1, 4, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_8 : (((chunkList 10 62 [2, 1, 4, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_9 : (((chunkList 10 62 [2, 1, 4, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_10 : (((chunkList 10 62 [2, 1, 4, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_11 : (((chunkList 10 62 [2, 1, 4, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_12 : (((chunkList 10 62 [2, 1, 4, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_13 : (((chunkList 10 62 [2, 1, 4, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_14 : (((chunkList 10 62 [2, 1, 4, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_15 : (((chunkList 10 62 [2, 1, 4, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_16 : (((chunkList 10 62 [2, 1, 4, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_17 : (((chunkList 10 62 [2, 1, 4, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_18 : (((chunkList 10 62 [2, 1, 4, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_19 : (((chunkList 10 62 [2, 1, 4, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_20 : (((chunkList 10 62 [2, 1, 4, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_21 : (((chunkList 10 62 [2, 1, 4, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_22 : (((chunkList 10 62 [2, 1, 4, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_23 : (((chunkList 10 62 [2, 1, 4, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_24 : (((chunkList 10 62 [2, 1, 4, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_25 : (((chunkList 10 62 [2, 1, 4, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_26 : (((chunkList 10 62 [2, 1, 4, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_27 : (((chunkList 10 62 [2, 1, 4, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_28 : (((chunkList 10 62 [2, 1, 4, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_29 : (((chunkList 10 62 [2, 1, 4, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_30 : (((chunkList 10 62 [2, 1, 4, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_31 : (((chunkList 10 62 [2, 1, 4, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_32 : (((chunkList 10 62 [2, 1, 4, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_33 : (((chunkList 10 62 [2, 1, 4, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_34 : (((chunkList 10 62 [2, 1, 4, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_35 : (((chunkList 10 62 [2, 1, 4, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_36 : (((chunkList 10 62 [2, 1, 4, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_37 : (((chunkList 10 62 [2, 1, 4, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_38 : (((chunkList 10 62 [2, 1, 4, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_39 : (((chunkList 10 62 [2, 1, 4, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_40 : (((chunkList 10 62 [2, 1, 4, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_41 : (((chunkList 10 62 [2, 1, 4, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_42 : (((chunkList 10 62 [2, 1, 4, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_43 : (((chunkList 10 62 [2, 1, 4, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_44 : (((chunkList 10 62 [2, 1, 4, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_45 : (((chunkList 10 62 [2, 1, 4, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_46 : (((chunkList 10 62 [2, 1, 4, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_47 : (((chunkList 10 62 [2, 1, 4, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_48 : (((chunkList 10 62 [2, 1, 4, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_49 : (((chunkList 10 62 [2, 1, 4, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_50 : (((chunkList 10 62 [2, 1, 4, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_51 : (((chunkList 10 62 [2, 1, 4, 0]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_52 : (((chunkList 10 62 [2, 1, 4, 0]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751_53 : (((chunkList 10 62 [2, 1, 4, 0]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_751 : (((permsInBallAux 4 0 62 (List.range 10)).drop 751).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 751).take 1 = [[2, 1, 4, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 54 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_751_0
    · exact ball11_pre_751_1
    · exact ball11_pre_751_2
    · exact ball11_pre_751_3
    · exact ball11_pre_751_4
    · exact ball11_pre_751_5
    · exact ball11_pre_751_6
    · exact ball11_pre_751_7
    · exact ball11_pre_751_8
    · exact ball11_pre_751_9
    · exact ball11_pre_751_10
    · exact ball11_pre_751_11
    · exact ball11_pre_751_12
    · exact ball11_pre_751_13
    · exact ball11_pre_751_14
    · exact ball11_pre_751_15
    · exact ball11_pre_751_16
    · exact ball11_pre_751_17
    · exact ball11_pre_751_18
    · exact ball11_pre_751_19
    · exact ball11_pre_751_20
    · exact ball11_pre_751_21
    · exact ball11_pre_751_22
    · exact ball11_pre_751_23
    · exact ball11_pre_751_24
    · exact ball11_pre_751_25
    · exact ball11_pre_751_26
    · exact ball11_pre_751_27
    · exact ball11_pre_751_28
    · exact ball11_pre_751_29
    · exact ball11_pre_751_30
    · exact ball11_pre_751_31
    · exact ball11_pre_751_32
    · exact ball11_pre_751_33
    · exact ball11_pre_751_34
    · exact ball11_pre_751_35
    · exact ball11_pre_751_36
    · exact ball11_pre_751_37
    · exact ball11_pre_751_38
    · exact ball11_pre_751_39
    · exact ball11_pre_751_40
    · exact ball11_pre_751_41
    · exact ball11_pre_751_42
    · exact ball11_pre_751_43
    · exact ball11_pre_751_44
    · exact ball11_pre_751_45
    · exact ball11_pre_751_46
    · exact ball11_pre_751_47
    · exact ball11_pre_751_48
    · exact ball11_pre_751_49
    · exact ball11_pre_751_50
    · exact ball11_pre_751_51
    · exact ball11_pre_751_52
    · exact ball11_pre_751_53
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_787 : (((permsInBallAux 4 0 62 (List.range 10)).drop 787).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_0 : (((chunkList 10 62 [2, 3, 0, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_1 : (((chunkList 10 62 [2, 3, 0, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_2 : (((chunkList 10 62 [2, 3, 0, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_3 : (((chunkList 10 62 [2, 3, 0, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_4 : (((chunkList 10 62 [2, 3, 0, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_5 : (((chunkList 10 62 [2, 3, 0, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_6 : (((chunkList 10 62 [2, 3, 0, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_7 : (((chunkList 10 62 [2, 3, 0, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_8 : (((chunkList 10 62 [2, 3, 0, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_9 : (((chunkList 10 62 [2, 3, 0, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_10 : (((chunkList 10 62 [2, 3, 0, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_11 : (((chunkList 10 62 [2, 3, 0, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_12 : (((chunkList 10 62 [2, 3, 0, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_13 : (((chunkList 10 62 [2, 3, 0, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_14 : (((chunkList 10 62 [2, 3, 0, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_15 : (((chunkList 10 62 [2, 3, 0, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_16 : (((chunkList 10 62 [2, 3, 0, 4]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_17 : (((chunkList 10 62 [2, 3, 0, 4]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_18 : (((chunkList 10 62 [2, 3, 0, 4]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_19 : (((chunkList 10 62 [2, 3, 0, 4]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_20 : (((chunkList 10 62 [2, 3, 0, 4]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_21 : (((chunkList 10 62 [2, 3, 0, 4]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_22 : (((chunkList 10 62 [2, 3, 0, 4]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_23 : (((chunkList 10 62 [2, 3, 0, 4]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_24 : (((chunkList 10 62 [2, 3, 0, 4]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_25 : (((chunkList 10 62 [2, 3, 0, 4]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_26 : (((chunkList 10 62 [2, 3, 0, 4]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_27 : (((chunkList 10 62 [2, 3, 0, 4]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_28 : (((chunkList 10 62 [2, 3, 0, 4]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_29 : (((chunkList 10 62 [2, 3, 0, 4]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_30 : (((chunkList 10 62 [2, 3, 0, 4]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_31 : (((chunkList 10 62 [2, 3, 0, 4]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_32 : (((chunkList 10 62 [2, 3, 0, 4]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_33 : (((chunkList 10 62 [2, 3, 0, 4]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790_34 : (((chunkList 10 62 [2, 3, 0, 4]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_790 : (((permsInBallAux 4 0 62 (List.range 10)).drop 790).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 790).take 1 = [[2, 3, 0, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 35 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_790_0
    · exact ball11_pre_790_1
    · exact ball11_pre_790_2
    · exact ball11_pre_790_3
    · exact ball11_pre_790_4
    · exact ball11_pre_790_5
    · exact ball11_pre_790_6
    · exact ball11_pre_790_7
    · exact ball11_pre_790_8
    · exact ball11_pre_790_9
    · exact ball11_pre_790_10
    · exact ball11_pre_790_11
    · exact ball11_pre_790_12
    · exact ball11_pre_790_13
    · exact ball11_pre_790_14
    · exact ball11_pre_790_15
    · exact ball11_pre_790_16
    · exact ball11_pre_790_17
    · exact ball11_pre_790_18
    · exact ball11_pre_790_19
    · exact ball11_pre_790_20
    · exact ball11_pre_790_21
    · exact ball11_pre_790_22
    · exact ball11_pre_790_23
    · exact ball11_pre_790_24
    · exact ball11_pre_790_25
    · exact ball11_pre_790_26
    · exact ball11_pre_790_27
    · exact ball11_pre_790_28
    · exact ball11_pre_790_29
    · exact ball11_pre_790_30
    · exact ball11_pre_790_31
    · exact ball11_pre_790_32
    · exact ball11_pre_790_33
    · exact ball11_pre_790_34
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_0 : (((chunkList 10 62 [2, 3, 5, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_1 : (((chunkList 10 62 [2, 3, 5, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_2 : (((chunkList 10 62 [2, 3, 5, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_3 : (((chunkList 10 62 [2, 3, 5, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_4 : (((chunkList 10 62 [2, 3, 5, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_5 : (((chunkList 10 62 [2, 3, 5, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_6 : (((chunkList 10 62 [2, 3, 5, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_7 : (((chunkList 10 62 [2, 3, 5, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_8 : (((chunkList 10 62 [2, 3, 5, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_9 : (((chunkList 10 62 [2, 3, 5, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_10 : (((chunkList 10 62 [2, 3, 5, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_11 : (((chunkList 10 62 [2, 3, 5, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811_12 : (((chunkList 10 62 [2, 3, 5, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_811 : (((permsInBallAux 4 0 62 (List.range 10)).drop 811).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 811).take 1 = [[2, 3, 5, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 13 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_811_0
    · exact ball11_pre_811_1
    · exact ball11_pre_811_2
    · exact ball11_pre_811_3
    · exact ball11_pre_811_4
    · exact ball11_pre_811_5
    · exact ball11_pre_811_6
    · exact ball11_pre_811_7
    · exact ball11_pre_811_8
    · exact ball11_pre_811_9
    · exact ball11_pre_811_10
    · exact ball11_pre_811_11
    · exact ball11_pre_811_12
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_838 : (((permsInBallAux 4 0 62 (List.range 10)).drop 838).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_890 : (((permsInBallAux 4 0 62 (List.range 10)).drop 890).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_907_0 : (((chunkList 10 62 [2, 5, 4, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_907_1 : (((chunkList 10 62 [2, 5, 4, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_907 : (((permsInBallAux 4 0 62 (List.range 10)).drop 907).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 907).take 1 = [[2, 5, 4, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_907_0
    · exact ball11_pre_907_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_0 : (((chunkList 10 62 [2, 6, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_1 : (((chunkList 10 62 [2, 6, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_2 : (((chunkList 10 62 [2, 6, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_3 : (((chunkList 10 62 [2, 6, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_4 : (((chunkList 10 62 [2, 6, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_5 : (((chunkList 10 62 [2, 6, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_6 : (((chunkList 10 62 [2, 6, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_7 : (((chunkList 10 62 [2, 6, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_8 : (((chunkList 10 62 [2, 6, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_9 : (((chunkList 10 62 [2, 6, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_10 : (((chunkList 10 62 [2, 6, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_11 : (((chunkList 10 62 [2, 6, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_12 : (((chunkList 10 62 [2, 6, 0, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_13 : (((chunkList 10 62 [2, 6, 0, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926_14 : (((chunkList 10 62 [2, 6, 0, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_926 : (((permsInBallAux 4 0 62 (List.range 10)).drop 926).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 926).take 1 = [[2, 6, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 15 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_926_0
    · exact ball11_pre_926_1
    · exact ball11_pre_926_2
    · exact ball11_pre_926_3
    · exact ball11_pre_926_4
    · exact ball11_pre_926_5
    · exact ball11_pre_926_6
    · exact ball11_pre_926_7
    · exact ball11_pre_926_8
    · exact ball11_pre_926_9
    · exact ball11_pre_926_10
    · exact ball11_pre_926_11
    · exact ball11_pre_926_12
    · exact ball11_pre_926_13
    · exact ball11_pre_926_14
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_930 : (((permsInBallAux 4 0 62 (List.range 10)).drop 930).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_967 : (((permsInBallAux 4 0 62 (List.range 10)).drop 967).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_992 : (((permsInBallAux 4 0 62 (List.range 10)).drop 992).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_0 : (((chunkList 10 62 [3, 0, 1, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_1 : (((chunkList 10 62 [3, 0, 1, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_2 : (((chunkList 10 62 [3, 0, 1, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_3 : (((chunkList 10 62 [3, 0, 1, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_4 : (((chunkList 10 62 [3, 0, 1, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_5 : (((chunkList 10 62 [3, 0, 1, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_6 : (((chunkList 10 62 [3, 0, 1, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_7 : (((chunkList 10 62 [3, 0, 1, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_8 : (((chunkList 10 62 [3, 0, 1, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_9 : (((chunkList 10 62 [3, 0, 1, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_10 : (((chunkList 10 62 [3, 0, 1, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_11 : (((chunkList 10 62 [3, 0, 1, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_12 : (((chunkList 10 62 [3, 0, 1, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_13 : (((chunkList 10 62 [3, 0, 1, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_14 : (((chunkList 10 62 [3, 0, 1, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_15 : (((chunkList 10 62 [3, 0, 1, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_16 : (((chunkList 10 62 [3, 0, 1, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_17 : (((chunkList 10 62 [3, 0, 1, 2]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_18 : (((chunkList 10 62 [3, 0, 1, 2]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_19 : (((chunkList 10 62 [3, 0, 1, 2]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_20 : (((chunkList 10 62 [3, 0, 1, 2]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_21 : (((chunkList 10 62 [3, 0, 1, 2]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_22 : (((chunkList 10 62 [3, 0, 1, 2]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_23 : (((chunkList 10 62 [3, 0, 1, 2]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_24 : (((chunkList 10 62 [3, 0, 1, 2]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_25 : (((chunkList 10 62 [3, 0, 1, 2]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_26 : (((chunkList 10 62 [3, 0, 1, 2]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_27 : (((chunkList 10 62 [3, 0, 1, 2]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_28 : (((chunkList 10 62 [3, 0, 1, 2]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_29 : (((chunkList 10 62 [3, 0, 1, 2]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_30 : (((chunkList 10 62 [3, 0, 1, 2]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_31 : (((chunkList 10 62 [3, 0, 1, 2]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_32 : (((chunkList 10 62 [3, 0, 1, 2]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_33 : (((chunkList 10 62 [3, 0, 1, 2]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_34 : (((chunkList 10 62 [3, 0, 1, 2]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_35 : (((chunkList 10 62 [3, 0, 1, 2]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_36 : (((chunkList 10 62 [3, 0, 1, 2]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_37 : (((chunkList 10 62 [3, 0, 1, 2]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_38 : (((chunkList 10 62 [3, 0, 1, 2]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_39 : (((chunkList 10 62 [3, 0, 1, 2]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_40 : (((chunkList 10 62 [3, 0, 1, 2]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_41 : (((chunkList 10 62 [3, 0, 1, 2]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_42 : (((chunkList 10 62 [3, 0, 1, 2]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_43 : (((chunkList 10 62 [3, 0, 1, 2]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_44 : (((chunkList 10 62 [3, 0, 1, 2]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_45 : (((chunkList 10 62 [3, 0, 1, 2]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_46 : (((chunkList 10 62 [3, 0, 1, 2]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_47 : (((chunkList 10 62 [3, 0, 1, 2]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_48 : (((chunkList 10 62 [3, 0, 1, 2]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_49 : (((chunkList 10 62 [3, 0, 1, 2]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_50 : (((chunkList 10 62 [3, 0, 1, 2]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_51 : (((chunkList 10 62 [3, 0, 1, 2]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_52 : (((chunkList 10 62 [3, 0, 1, 2]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_53 : (((chunkList 10 62 [3, 0, 1, 2]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_54 : (((chunkList 10 62 [3, 0, 1, 2]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_55 : (((chunkList 10 62 [3, 0, 1, 2]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_56 : (((chunkList 10 62 [3, 0, 1, 2]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_57 : (((chunkList 10 62 [3, 0, 1, 2]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_58 : (((chunkList 10 62 [3, 0, 1, 2]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_59 : (((chunkList 10 62 [3, 0, 1, 2]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_60 : (((chunkList 10 62 [3, 0, 1, 2]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_61 : (((chunkList 10 62 [3, 0, 1, 2]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_62 : (((chunkList 10 62 [3, 0, 1, 2]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_63 : (((chunkList 10 62 [3, 0, 1, 2]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_64 : (((chunkList 10 62 [3, 0, 1, 2]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_65 : (((chunkList 10 62 [3, 0, 1, 2]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_66 : (((chunkList 10 62 [3, 0, 1, 2]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_67 : (((chunkList 10 62 [3, 0, 1, 2]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_68 : (((chunkList 10 62 [3, 0, 1, 2]).drop (68 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_69 : (((chunkList 10 62 [3, 0, 1, 2]).drop (69 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_70 : (((chunkList 10 62 [3, 0, 1, 2]).drop (70 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_71 : (((chunkList 10 62 [3, 0, 1, 2]).drop (71 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_72 : (((chunkList 10 62 [3, 0, 1, 2]).drop (72 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002_73 : (((chunkList 10 62 [3, 0, 1, 2]).drop (73 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1002 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1002).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1002).take 1 = [[3, 0, 1, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 74 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1002_0
    · exact ball11_pre_1002_1
    · exact ball11_pre_1002_2
    · exact ball11_pre_1002_3
    · exact ball11_pre_1002_4
    · exact ball11_pre_1002_5
    · exact ball11_pre_1002_6
    · exact ball11_pre_1002_7
    · exact ball11_pre_1002_8
    · exact ball11_pre_1002_9
    · exact ball11_pre_1002_10
    · exact ball11_pre_1002_11
    · exact ball11_pre_1002_12
    · exact ball11_pre_1002_13
    · exact ball11_pre_1002_14
    · exact ball11_pre_1002_15
    · exact ball11_pre_1002_16
    · exact ball11_pre_1002_17
    · exact ball11_pre_1002_18
    · exact ball11_pre_1002_19
    · exact ball11_pre_1002_20
    · exact ball11_pre_1002_21
    · exact ball11_pre_1002_22
    · exact ball11_pre_1002_23
    · exact ball11_pre_1002_24
    · exact ball11_pre_1002_25
    · exact ball11_pre_1002_26
    · exact ball11_pre_1002_27
    · exact ball11_pre_1002_28
    · exact ball11_pre_1002_29
    · exact ball11_pre_1002_30
    · exact ball11_pre_1002_31
    · exact ball11_pre_1002_32
    · exact ball11_pre_1002_33
    · exact ball11_pre_1002_34
    · exact ball11_pre_1002_35
    · exact ball11_pre_1002_36
    · exact ball11_pre_1002_37
    · exact ball11_pre_1002_38
    · exact ball11_pre_1002_39
    · exact ball11_pre_1002_40
    · exact ball11_pre_1002_41
    · exact ball11_pre_1002_42
    · exact ball11_pre_1002_43
    · exact ball11_pre_1002_44
    · exact ball11_pre_1002_45
    · exact ball11_pre_1002_46
    · exact ball11_pre_1002_47
    · exact ball11_pre_1002_48
    · exact ball11_pre_1002_49
    · exact ball11_pre_1002_50
    · exact ball11_pre_1002_51
    · exact ball11_pre_1002_52
    · exact ball11_pre_1002_53
    · exact ball11_pre_1002_54
    · exact ball11_pre_1002_55
    · exact ball11_pre_1002_56
    · exact ball11_pre_1002_57
    · exact ball11_pre_1002_58
    · exact ball11_pre_1002_59
    · exact ball11_pre_1002_60
    · exact ball11_pre_1002_61
    · exact ball11_pre_1002_62
    · exact ball11_pre_1002_63
    · exact ball11_pre_1002_64
    · exact ball11_pre_1002_65
    · exact ball11_pre_1002_66
    · exact ball11_pre_1002_67
    · exact ball11_pre_1002_68
    · exact ball11_pre_1002_69
    · exact ball11_pre_1002_70
    · exact ball11_pre_1002_71
    · exact ball11_pre_1002_72
    · exact ball11_pre_1002_73
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_0 : (((chunkList 10 62 [3, 0, 6, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_1 : (((chunkList 10 62 [3, 0, 6, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_2 : (((chunkList 10 62 [3, 0, 6, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_3 : (((chunkList 10 62 [3, 0, 6, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_4 : (((chunkList 10 62 [3, 0, 6, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032_5 : (((chunkList 10 62 [3, 0, 6, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1032 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1032).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1032).take 1 = [[3, 0, 6, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1032_0
    · exact ball11_pre_1032_1
    · exact ball11_pre_1032_2
    · exact ball11_pre_1032_3
    · exact ball11_pre_1032_4
    · exact ball11_pre_1032_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_0 : (((chunkList 10 62 [3, 1, 2, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_1 : (((chunkList 10 62 [3, 1, 2, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_2 : (((chunkList 10 62 [3, 1, 2, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_3 : (((chunkList 10 62 [3, 1, 2, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_4 : (((chunkList 10 62 [3, 1, 2, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_5 : (((chunkList 10 62 [3, 1, 2, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_6 : (((chunkList 10 62 [3, 1, 2, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_7 : (((chunkList 10 62 [3, 1, 2, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_8 : (((chunkList 10 62 [3, 1, 2, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_9 : (((chunkList 10 62 [3, 1, 2, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_10 : (((chunkList 10 62 [3, 1, 2, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_11 : (((chunkList 10 62 [3, 1, 2, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_12 : (((chunkList 10 62 [3, 1, 2, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_13 : (((chunkList 10 62 [3, 1, 2, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_14 : (((chunkList 10 62 [3, 1, 2, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_15 : (((chunkList 10 62 [3, 1, 2, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_16 : (((chunkList 10 62 [3, 1, 2, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_17 : (((chunkList 10 62 [3, 1, 2, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_18 : (((chunkList 10 62 [3, 1, 2, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_19 : (((chunkList 10 62 [3, 1, 2, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_20 : (((chunkList 10 62 [3, 1, 2, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_21 : (((chunkList 10 62 [3, 1, 2, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_22 : (((chunkList 10 62 [3, 1, 2, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_23 : (((chunkList 10 62 [3, 1, 2, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_24 : (((chunkList 10 62 [3, 1, 2, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_25 : (((chunkList 10 62 [3, 1, 2, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_26 : (((chunkList 10 62 [3, 1, 2, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_27 : (((chunkList 10 62 [3, 1, 2, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_28 : (((chunkList 10 62 [3, 1, 2, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_29 : (((chunkList 10 62 [3, 1, 2, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_30 : (((chunkList 10 62 [3, 1, 2, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_31 : (((chunkList 10 62 [3, 1, 2, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_32 : (((chunkList 10 62 [3, 1, 2, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_33 : (((chunkList 10 62 [3, 1, 2, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_34 : (((chunkList 10 62 [3, 1, 2, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_35 : (((chunkList 10 62 [3, 1, 2, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_36 : (((chunkList 10 62 [3, 1, 2, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_37 : (((chunkList 10 62 [3, 1, 2, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_38 : (((chunkList 10 62 [3, 1, 2, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_39 : (((chunkList 10 62 [3, 1, 2, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_40 : (((chunkList 10 62 [3, 1, 2, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_41 : (((chunkList 10 62 [3, 1, 2, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_42 : (((chunkList 10 62 [3, 1, 2, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_43 : (((chunkList 10 62 [3, 1, 2, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_44 : (((chunkList 10 62 [3, 1, 2, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_45 : (((chunkList 10 62 [3, 1, 2, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_46 : (((chunkList 10 62 [3, 1, 2, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_47 : (((chunkList 10 62 [3, 1, 2, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_48 : (((chunkList 10 62 [3, 1, 2, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_49 : (((chunkList 10 62 [3, 1, 2, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_50 : (((chunkList 10 62 [3, 1, 2, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_51 : (((chunkList 10 62 [3, 1, 2, 0]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_52 : (((chunkList 10 62 [3, 1, 2, 0]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_53 : (((chunkList 10 62 [3, 1, 2, 0]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_54 : (((chunkList 10 62 [3, 1, 2, 0]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_55 : (((chunkList 10 62 [3, 1, 2, 0]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_56 : (((chunkList 10 62 [3, 1, 2, 0]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_57 : (((chunkList 10 62 [3, 1, 2, 0]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_58 : (((chunkList 10 62 [3, 1, 2, 0]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_59 : (((chunkList 10 62 [3, 1, 2, 0]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_60 : (((chunkList 10 62 [3, 1, 2, 0]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_61 : (((chunkList 10 62 [3, 1, 2, 0]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_62 : (((chunkList 10 62 [3, 1, 2, 0]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_63 : (((chunkList 10 62 [3, 1, 2, 0]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058_64 : (((chunkList 10 62 [3, 1, 2, 0]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1058 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1058).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1058).take 1 = [[3, 1, 2, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 65 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1058_0
    · exact ball11_pre_1058_1
    · exact ball11_pre_1058_2
    · exact ball11_pre_1058_3
    · exact ball11_pre_1058_4
    · exact ball11_pre_1058_5
    · exact ball11_pre_1058_6
    · exact ball11_pre_1058_7
    · exact ball11_pre_1058_8
    · exact ball11_pre_1058_9
    · exact ball11_pre_1058_10
    · exact ball11_pre_1058_11
    · exact ball11_pre_1058_12
    · exact ball11_pre_1058_13
    · exact ball11_pre_1058_14
    · exact ball11_pre_1058_15
    · exact ball11_pre_1058_16
    · exact ball11_pre_1058_17
    · exact ball11_pre_1058_18
    · exact ball11_pre_1058_19
    · exact ball11_pre_1058_20
    · exact ball11_pre_1058_21
    · exact ball11_pre_1058_22
    · exact ball11_pre_1058_23
    · exact ball11_pre_1058_24
    · exact ball11_pre_1058_25
    · exact ball11_pre_1058_26
    · exact ball11_pre_1058_27
    · exact ball11_pre_1058_28
    · exact ball11_pre_1058_29
    · exact ball11_pre_1058_30
    · exact ball11_pre_1058_31
    · exact ball11_pre_1058_32
    · exact ball11_pre_1058_33
    · exact ball11_pre_1058_34
    · exact ball11_pre_1058_35
    · exact ball11_pre_1058_36
    · exact ball11_pre_1058_37
    · exact ball11_pre_1058_38
    · exact ball11_pre_1058_39
    · exact ball11_pre_1058_40
    · exact ball11_pre_1058_41
    · exact ball11_pre_1058_42
    · exact ball11_pre_1058_43
    · exact ball11_pre_1058_44
    · exact ball11_pre_1058_45
    · exact ball11_pre_1058_46
    · exact ball11_pre_1058_47
    · exact ball11_pre_1058_48
    · exact ball11_pre_1058_49
    · exact ball11_pre_1058_50
    · exact ball11_pre_1058_51
    · exact ball11_pre_1058_52
    · exact ball11_pre_1058_53
    · exact ball11_pre_1058_54
    · exact ball11_pre_1058_55
    · exact ball11_pre_1058_56
    · exact ball11_pre_1058_57
    · exact ball11_pre_1058_58
    · exact ball11_pre_1058_59
    · exact ball11_pre_1058_60
    · exact ball11_pre_1058_61
    · exact ball11_pre_1058_62
    · exact ball11_pre_1058_63
    · exact ball11_pre_1058_64
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1064 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1064).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1092 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1092).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1121 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1121).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_0 : (((chunkList 10 62 [3, 4, 1, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_1 : (((chunkList 10 62 [3, 4, 1, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_2 : (((chunkList 10 62 [3, 4, 1, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_3 : (((chunkList 10 62 [3, 4, 1, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_4 : (((chunkList 10 62 [3, 4, 1, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_5 : (((chunkList 10 62 [3, 4, 1, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_6 : (((chunkList 10 62 [3, 4, 1, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_7 : (((chunkList 10 62 [3, 4, 1, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_8 : (((chunkList 10 62 [3, 4, 1, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_9 : (((chunkList 10 62 [3, 4, 1, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_10 : (((chunkList 10 62 [3, 4, 1, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_11 : (((chunkList 10 62 [3, 4, 1, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_12 : (((chunkList 10 62 [3, 4, 1, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_13 : (((chunkList 10 62 [3, 4, 1, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_14 : (((chunkList 10 62 [3, 4, 1, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_15 : (((chunkList 10 62 [3, 4, 1, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157_16 : (((chunkList 10 62 [3, 4, 1, 2]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1157 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1157).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1157).take 1 = [[3, 4, 1, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 17 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1157_0
    · exact ball11_pre_1157_1
    · exact ball11_pre_1157_2
    · exact ball11_pre_1157_3
    · exact ball11_pre_1157_4
    · exact ball11_pre_1157_5
    · exact ball11_pre_1157_6
    · exact ball11_pre_1157_7
    · exact ball11_pre_1157_8
    · exact ball11_pre_1157_9
    · exact ball11_pre_1157_10
    · exact ball11_pre_1157_11
    · exact ball11_pre_1157_12
    · exact ball11_pre_1157_13
    · exact ball11_pre_1157_14
    · exact ball11_pre_1157_15
    · exact ball11_pre_1157_16
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1165_0 : (((chunkList 10 62 [3, 4, 2, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1165_1 : (((chunkList 10 62 [3, 4, 2, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1165_2 : (((chunkList 10 62 [3, 4, 2, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1165 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1165).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1165).take 1 = [[3, 4, 2, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1165_0
    · exact ball11_pre_1165_1
    · exact ball11_pre_1165_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1167 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1167).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1193 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1193).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1202 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1202).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233_0 : (((chunkList 10 62 [3, 6, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233_1 : (((chunkList 10 62 [3, 6, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233_2 : (((chunkList 10 62 [3, 6, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233_3 : (((chunkList 10 62 [3, 6, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233_4 : (((chunkList 10 62 [3, 6, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1233 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1233).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1233).take 1 = [[3, 6, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1233_0
    · exact ball11_pre_1233_1
    · exact ball11_pre_1233_2
    · exact ball11_pre_1233_3
    · exact ball11_pre_1233_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1238 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1238).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1267 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1267).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_0 : (((chunkList 10 62 [4, 0, 1, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_1 : (((chunkList 10 62 [4, 0, 1, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_2 : (((chunkList 10 62 [4, 0, 1, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_3 : (((chunkList 10 62 [4, 0, 1, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_4 : (((chunkList 10 62 [4, 0, 1, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_5 : (((chunkList 10 62 [4, 0, 1, 7]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_6 : (((chunkList 10 62 [4, 0, 1, 7]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_7 : (((chunkList 10 62 [4, 0, 1, 7]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291_8 : (((chunkList 10 62 [4, 0, 1, 7]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1291 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1291).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1291).take 1 = [[4, 0, 1, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 9 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1291_0
    · exact ball11_pre_1291_1
    · exact ball11_pre_1291_2
    · exact ball11_pre_1291_3
    · exact ball11_pre_1291_4
    · exact ball11_pre_1291_5
    · exact ball11_pre_1291_6
    · exact ball11_pre_1291_7
    · exact ball11_pre_1291_8
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1312 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1312).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_0 : (((chunkList 10 62 [4, 1, 3, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_1 : (((chunkList 10 62 [4, 1, 3, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_2 : (((chunkList 10 62 [4, 1, 3, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_3 : (((chunkList 10 62 [4, 1, 3, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_4 : (((chunkList 10 62 [4, 1, 3, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_5 : (((chunkList 10 62 [4, 1, 3, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_6 : (((chunkList 10 62 [4, 1, 3, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_7 : (((chunkList 10 62 [4, 1, 3, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_8 : (((chunkList 10 62 [4, 1, 3, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_9 : (((chunkList 10 62 [4, 1, 3, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_10 : (((chunkList 10 62 [4, 1, 3, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_11 : (((chunkList 10 62 [4, 1, 3, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_12 : (((chunkList 10 62 [4, 1, 3, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_13 : (((chunkList 10 62 [4, 1, 3, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_14 : (((chunkList 10 62 [4, 1, 3, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_15 : (((chunkList 10 62 [4, 1, 3, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_16 : (((chunkList 10 62 [4, 1, 3, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_17 : (((chunkList 10 62 [4, 1, 3, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_18 : (((chunkList 10 62 [4, 1, 3, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_19 : (((chunkList 10 62 [4, 1, 3, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_20 : (((chunkList 10 62 [4, 1, 3, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_21 : (((chunkList 10 62 [4, 1, 3, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_22 : (((chunkList 10 62 [4, 1, 3, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_23 : (((chunkList 10 62 [4, 1, 3, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_24 : (((chunkList 10 62 [4, 1, 3, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_25 : (((chunkList 10 62 [4, 1, 3, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_26 : (((chunkList 10 62 [4, 1, 3, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_27 : (((chunkList 10 62 [4, 1, 3, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345_28 : (((chunkList 10 62 [4, 1, 3, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1345 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1345).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1345).take 1 = [[4, 1, 3, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 29 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1345_0
    · exact ball11_pre_1345_1
    · exact ball11_pre_1345_2
    · exact ball11_pre_1345_3
    · exact ball11_pre_1345_4
    · exact ball11_pre_1345_5
    · exact ball11_pre_1345_6
    · exact ball11_pre_1345_7
    · exact ball11_pre_1345_8
    · exact ball11_pre_1345_9
    · exact ball11_pre_1345_10
    · exact ball11_pre_1345_11
    · exact ball11_pre_1345_12
    · exact ball11_pre_1345_13
    · exact ball11_pre_1345_14
    · exact ball11_pre_1345_15
    · exact ball11_pre_1345_16
    · exact ball11_pre_1345_17
    · exact ball11_pre_1345_18
    · exact ball11_pre_1345_19
    · exact ball11_pre_1345_20
    · exact ball11_pre_1345_21
    · exact ball11_pre_1345_22
    · exact ball11_pre_1345_23
    · exact ball11_pre_1345_24
    · exact ball11_pre_1345_25
    · exact ball11_pre_1345_26
    · exact ball11_pre_1345_27
    · exact ball11_pre_1345_28
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1364 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1364).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1398_0 : (((chunkList 10 62 [4, 2, 5, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1398_1 : (((chunkList 10 62 [4, 2, 5, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1398 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1398).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1398).take 1 = [[4, 2, 5, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1398_0
    · exact ball11_pre_1398_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1409 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1409).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_0 : (((chunkList 10 62 [4, 3, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_1 : (((chunkList 10 62 [4, 3, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_2 : (((chunkList 10 62 [4, 3, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_3 : (((chunkList 10 62 [4, 3, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_4 : (((chunkList 10 62 [4, 3, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_5 : (((chunkList 10 62 [4, 3, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_6 : (((chunkList 10 62 [4, 3, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_7 : (((chunkList 10 62 [4, 3, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_8 : (((chunkList 10 62 [4, 3, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_9 : (((chunkList 10 62 [4, 3, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_10 : (((chunkList 10 62 [4, 3, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_11 : (((chunkList 10 62 [4, 3, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_12 : (((chunkList 10 62 [4, 3, 0, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_13 : (((chunkList 10 62 [4, 3, 0, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_14 : (((chunkList 10 62 [4, 3, 0, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_15 : (((chunkList 10 62 [4, 3, 0, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_16 : (((chunkList 10 62 [4, 3, 0, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_17 : (((chunkList 10 62 [4, 3, 0, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_18 : (((chunkList 10 62 [4, 3, 0, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_19 : (((chunkList 10 62 [4, 3, 0, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_20 : (((chunkList 10 62 [4, 3, 0, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_21 : (((chunkList 10 62 [4, 3, 0, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_22 : (((chunkList 10 62 [4, 3, 0, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_23 : (((chunkList 10 62 [4, 3, 0, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_24 : (((chunkList 10 62 [4, 3, 0, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419_25 : (((chunkList 10 62 [4, 3, 0, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1419 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1419).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1419).take 1 = [[4, 3, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 26 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1419_0
    · exact ball11_pre_1419_1
    · exact ball11_pre_1419_2
    · exact ball11_pre_1419_3
    · exact ball11_pre_1419_4
    · exact ball11_pre_1419_5
    · exact ball11_pre_1419_6
    · exact ball11_pre_1419_7
    · exact ball11_pre_1419_8
    · exact ball11_pre_1419_9
    · exact ball11_pre_1419_10
    · exact ball11_pre_1419_11
    · exact ball11_pre_1419_12
    · exact ball11_pre_1419_13
    · exact ball11_pre_1419_14
    · exact ball11_pre_1419_15
    · exact ball11_pre_1419_16
    · exact ball11_pre_1419_17
    · exact ball11_pre_1419_18
    · exact ball11_pre_1419_19
    · exact ball11_pre_1419_20
    · exact ball11_pre_1419_21
    · exact ball11_pre_1419_22
    · exact ball11_pre_1419_23
    · exact ball11_pre_1419_24
    · exact ball11_pre_1419_25
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_0 : (((chunkList 10 62 [4, 3, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_1 : (((chunkList 10 62 [4, 3, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_2 : (((chunkList 10 62 [4, 3, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_3 : (((chunkList 10 62 [4, 3, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_4 : (((chunkList 10 62 [4, 3, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_5 : (((chunkList 10 62 [4, 3, 1, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_6 : (((chunkList 10 62 [4, 3, 1, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_7 : (((chunkList 10 62 [4, 3, 1, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_8 : (((chunkList 10 62 [4, 3, 1, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_9 : (((chunkList 10 62 [4, 3, 1, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_10 : (((chunkList 10 62 [4, 3, 1, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_11 : (((chunkList 10 62 [4, 3, 1, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_12 : (((chunkList 10 62 [4, 3, 1, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_13 : (((chunkList 10 62 [4, 3, 1, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_14 : (((chunkList 10 62 [4, 3, 1, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_15 : (((chunkList 10 62 [4, 3, 1, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_16 : (((chunkList 10 62 [4, 3, 1, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_17 : (((chunkList 10 62 [4, 3, 1, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_18 : (((chunkList 10 62 [4, 3, 1, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_19 : (((chunkList 10 62 [4, 3, 1, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_20 : (((chunkList 10 62 [4, 3, 1, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_21 : (((chunkList 10 62 [4, 3, 1, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426_22 : (((chunkList 10 62 [4, 3, 1, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1426 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1426).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1426).take 1 = [[4, 3, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 23 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1426_0
    · exact ball11_pre_1426_1
    · exact ball11_pre_1426_2
    · exact ball11_pre_1426_3
    · exact ball11_pre_1426_4
    · exact ball11_pre_1426_5
    · exact ball11_pre_1426_6
    · exact ball11_pre_1426_7
    · exact ball11_pre_1426_8
    · exact ball11_pre_1426_9
    · exact ball11_pre_1426_10
    · exact ball11_pre_1426_11
    · exact ball11_pre_1426_12
    · exact ball11_pre_1426_13
    · exact ball11_pre_1426_14
    · exact ball11_pre_1426_15
    · exact ball11_pre_1426_16
    · exact ball11_pre_1426_17
    · exact ball11_pre_1426_18
    · exact ball11_pre_1426_19
    · exact ball11_pre_1426_20
    · exact ball11_pre_1426_21
    · exact ball11_pre_1426_22
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1449 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1449).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1483 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1483).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1510 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1510).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1534 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1534).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1589 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1589).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1594_0 : (((chunkList 10 62 [5, 1, 4, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1594_1 : (((chunkList 10 62 [5, 1, 4, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1594_2 : (((chunkList 10 62 [5, 1, 4, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1594 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1594).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1594).take 1 = [[5, 1, 4, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1594_0
    · exact ball11_pre_1594_1
    · exact ball11_pre_1594_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1628 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1628).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1629_0 : (((chunkList 10 62 [5, 2, 4, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1629_1 : (((chunkList 10 62 [5, 2, 4, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1629_2 : (((chunkList 10 62 [5, 2, 4, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1629_3 : (((chunkList 10 62 [5, 2, 4, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1629 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1629).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1629).take 1 = [[5, 2, 4, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1629_0
    · exact ball11_pre_1629_1
    · exact ball11_pre_1629_2
    · exact ball11_pre_1629_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_0 : (((chunkList 10 62 [5, 3, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_1 : (((chunkList 10 62 [5, 3, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_2 : (((chunkList 10 62 [5, 3, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_3 : (((chunkList 10 62 [5, 3, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_4 : (((chunkList 10 62 [5, 3, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_5 : (((chunkList 10 62 [5, 3, 1, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_6 : (((chunkList 10 62 [5, 3, 1, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_7 : (((chunkList 10 62 [5, 3, 1, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_8 : (((chunkList 10 62 [5, 3, 1, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_9 : (((chunkList 10 62 [5, 3, 1, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652_10 : (((chunkList 10 62 [5, 3, 1, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1652 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1652).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1652).take 1 = [[5, 3, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1652_0
    · exact ball11_pre_1652_1
    · exact ball11_pre_1652_2
    · exact ball11_pre_1652_3
    · exact ball11_pre_1652_4
    · exact ball11_pre_1652_5
    · exact ball11_pre_1652_6
    · exact ball11_pre_1652_7
    · exact ball11_pre_1652_8
    · exact ball11_pre_1652_9
    · exact ball11_pre_1652_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1654_0 : (((chunkList 10 62 [5, 3, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1654_1 : (((chunkList 10 62 [5, 3, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1654 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1654).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1654).take 1 = [[5, 3, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1654_0
    · exact ball11_pre_1654_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1666 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1666).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1699 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1699).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1723 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1723).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741_0 : (((chunkList 10 62 [6, 0, 3, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741_1 : (((chunkList 10 62 [6, 0, 3, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741_2 : (((chunkList 10 62 [6, 0, 3, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741_3 : (((chunkList 10 62 [6, 0, 3, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741_4 : (((chunkList 10 62 [6, 0, 3, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1741 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1741).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1741).take 1 = [[6, 0, 3, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1741_0
    · exact ball11_pre_1741_1
    · exact ball11_pre_1741_2
    · exact ball11_pre_1741_3
    · exact ball11_pre_1741_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_0 : (((chunkList 10 62 [6, 1, 0, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_1 : (((chunkList 10 62 [6, 1, 0, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_2 : (((chunkList 10 62 [6, 1, 0, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_3 : (((chunkList 10 62 [6, 1, 0, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_4 : (((chunkList 10 62 [6, 1, 0, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_5 : (((chunkList 10 62 [6, 1, 0, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_6 : (((chunkList 10 62 [6, 1, 0, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757_7 : (((chunkList 10 62 [6, 1, 0, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1757 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1757).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1757).take 1 = [[6, 1, 0, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1757_0
    · exact ball11_pre_1757_1
    · exact ball11_pre_1757_2
    · exact ball11_pre_1757_3
    · exact ball11_pre_1757_4
    · exact ball11_pre_1757_5
    · exact ball11_pre_1757_6
    · exact ball11_pre_1757_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1771 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1771).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1806 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1806).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1837 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1837).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1861 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1861).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1883 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1883).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1891 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1891).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1918 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1918).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1943 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1943).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

end ToeplitzPerm
