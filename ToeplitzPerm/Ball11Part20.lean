import ToeplitzPerm.SmallCasesExt11

/-! In-kernel Ryser checks for `n = 11` (Δ-ball `2Δ ≤ 62`, length-4 prefixes, file 20 of 24).
Chunks with more than 8 permutations are split into sub-blocks. Zero `native_decide`. -/

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_0 : (((chunkList 10 62 [0, 1, 4, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_1 : (((chunkList 10 62 [0, 1, 4, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_2 : (((chunkList 10 62 [0, 1, 4, 8]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_3 : (((chunkList 10 62 [0, 1, 4, 8]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_4 : (((chunkList 10 62 [0, 1, 4, 8]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_5 : (((chunkList 10 62 [0, 1, 4, 8]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_6 : (((chunkList 10 62 [0, 1, 4, 8]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_7 : (((chunkList 10 62 [0, 1, 4, 8]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_8 : (((chunkList 10 62 [0, 1, 4, 8]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_9 : (((chunkList 10 62 [0, 1, 4, 8]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_10 : (((chunkList 10 62 [0, 1, 4, 8]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_11 : (((chunkList 10 62 [0, 1, 4, 8]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_12 : (((chunkList 10 62 [0, 1, 4, 8]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19_13 : (((chunkList 10 62 [0, 1, 4, 8]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_19 : (((permsInBallAux 4 0 62 (List.range 10)).drop 19).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 19).take 1 = [[0, 1, 4, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 14 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_19_0
    · exact ball11_pre_19_1
    · exact ball11_pre_19_2
    · exact ball11_pre_19_3
    · exact ball11_pre_19_4
    · exact ball11_pre_19_5
    · exact ball11_pre_19_6
    · exact ball11_pre_19_7
    · exact ball11_pre_19_8
    · exact ball11_pre_19_9
    · exact ball11_pre_19_10
    · exact ball11_pre_19_11
    · exact ball11_pre_19_12
    · exact ball11_pre_19_13
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_0 : (((chunkList 10 62 [0, 1, 6, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_1 : (((chunkList 10 62 [0, 1, 6, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_2 : (((chunkList 10 62 [0, 1, 6, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_3 : (((chunkList 10 62 [0, 1, 6, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_4 : (((chunkList 10 62 [0, 1, 6, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_5 : (((chunkList 10 62 [0, 1, 6, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_6 : (((chunkList 10 62 [0, 1, 6, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_7 : (((chunkList 10 62 [0, 1, 6, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_8 : (((chunkList 10 62 [0, 1, 6, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_9 : (((chunkList 10 62 [0, 1, 6, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_10 : (((chunkList 10 62 [0, 1, 6, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_11 : (((chunkList 10 62 [0, 1, 6, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_12 : (((chunkList 10 62 [0, 1, 6, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_13 : (((chunkList 10 62 [0, 1, 6, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_14 : (((chunkList 10 62 [0, 1, 6, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_15 : (((chunkList 10 62 [0, 1, 6, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_16 : (((chunkList 10 62 [0, 1, 6, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31_17 : (((chunkList 10 62 [0, 1, 6, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_31 : (((permsInBallAux 4 0 62 (List.range 10)).drop 31).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 31).take 1 = [[0, 1, 6, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 18 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_31_0
    · exact ball11_pre_31_1
    · exact ball11_pre_31_2
    · exact ball11_pre_31_3
    · exact ball11_pre_31_4
    · exact ball11_pre_31_5
    · exact ball11_pre_31_6
    · exact ball11_pre_31_7
    · exact ball11_pre_31_8
    · exact ball11_pre_31_9
    · exact ball11_pre_31_10
    · exact ball11_pre_31_11
    · exact ball11_pre_31_12
    · exact ball11_pre_31_13
    · exact ball11_pre_31_14
    · exact ball11_pre_31_15
    · exact ball11_pre_31_16
    · exact ball11_pre_31_17
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_0 : (((chunkList 10 62 [0, 2, 4, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_1 : (((chunkList 10 62 [0, 2, 4, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_2 : (((chunkList 10 62 [0, 2, 4, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_3 : (((chunkList 10 62 [0, 2, 4, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_4 : (((chunkList 10 62 [0, 2, 4, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_5 : (((chunkList 10 62 [0, 2, 4, 7]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_6 : (((chunkList 10 62 [0, 2, 4, 7]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_7 : (((chunkList 10 62 [0, 2, 4, 7]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_8 : (((chunkList 10 62 [0, 2, 4, 7]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_9 : (((chunkList 10 62 [0, 2, 4, 7]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_10 : (((chunkList 10 62 [0, 2, 4, 7]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_11 : (((chunkList 10 62 [0, 2, 4, 7]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_12 : (((chunkList 10 62 [0, 2, 4, 7]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71_13 : (((chunkList 10 62 [0, 2, 4, 7]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_71 : (((permsInBallAux 4 0 62 (List.range 10)).drop 71).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 71).take 1 = [[0, 2, 4, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 14 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_71_0
    · exact ball11_pre_71_1
    · exact ball11_pre_71_2
    · exact ball11_pre_71_3
    · exact ball11_pre_71_4
    · exact ball11_pre_71_5
    · exact ball11_pre_71_6
    · exact ball11_pre_71_7
    · exact ball11_pre_71_8
    · exact ball11_pre_71_9
    · exact ball11_pre_71_10
    · exact ball11_pre_71_11
    · exact ball11_pre_71_12
    · exact ball11_pre_71_13
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_0 : (((chunkList 10 62 [0, 2, 5, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_1 : (((chunkList 10 62 [0, 2, 5, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_2 : (((chunkList 10 62 [0, 2, 5, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_3 : (((chunkList 10 62 [0, 2, 5, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_4 : (((chunkList 10 62 [0, 2, 5, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_5 : (((chunkList 10 62 [0, 2, 5, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_6 : (((chunkList 10 62 [0, 2, 5, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_7 : (((chunkList 10 62 [0, 2, 5, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_8 : (((chunkList 10 62 [0, 2, 5, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_9 : (((chunkList 10 62 [0, 2, 5, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_10 : (((chunkList 10 62 [0, 2, 5, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_11 : (((chunkList 10 62 [0, 2, 5, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_12 : (((chunkList 10 62 [0, 2, 5, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_13 : (((chunkList 10 62 [0, 2, 5, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_14 : (((chunkList 10 62 [0, 2, 5, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_15 : (((chunkList 10 62 [0, 2, 5, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_16 : (((chunkList 10 62 [0, 2, 5, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_17 : (((chunkList 10 62 [0, 2, 5, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_18 : (((chunkList 10 62 [0, 2, 5, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_19 : (((chunkList 10 62 [0, 2, 5, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_20 : (((chunkList 10 62 [0, 2, 5, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_21 : (((chunkList 10 62 [0, 2, 5, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_22 : (((chunkList 10 62 [0, 2, 5, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_23 : (((chunkList 10 62 [0, 2, 5, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_24 : (((chunkList 10 62 [0, 2, 5, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_25 : (((chunkList 10 62 [0, 2, 5, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_26 : (((chunkList 10 62 [0, 2, 5, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_27 : (((chunkList 10 62 [0, 2, 5, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_28 : (((chunkList 10 62 [0, 2, 5, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_29 : (((chunkList 10 62 [0, 2, 5, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_30 : (((chunkList 10 62 [0, 2, 5, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_31 : (((chunkList 10 62 [0, 2, 5, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_32 : (((chunkList 10 62 [0, 2, 5, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_33 : (((chunkList 10 62 [0, 2, 5, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_34 : (((chunkList 10 62 [0, 2, 5, 1]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_35 : (((chunkList 10 62 [0, 2, 5, 1]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_36 : (((chunkList 10 62 [0, 2, 5, 1]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_37 : (((chunkList 10 62 [0, 2, 5, 1]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_38 : (((chunkList 10 62 [0, 2, 5, 1]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_39 : (((chunkList 10 62 [0, 2, 5, 1]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_40 : (((chunkList 10 62 [0, 2, 5, 1]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_41 : (((chunkList 10 62 [0, 2, 5, 1]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_42 : (((chunkList 10 62 [0, 2, 5, 1]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_43 : (((chunkList 10 62 [0, 2, 5, 1]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_44 : (((chunkList 10 62 [0, 2, 5, 1]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_45 : (((chunkList 10 62 [0, 2, 5, 1]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_46 : (((chunkList 10 62 [0, 2, 5, 1]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_47 : (((chunkList 10 62 [0, 2, 5, 1]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_48 : (((chunkList 10 62 [0, 2, 5, 1]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_49 : (((chunkList 10 62 [0, 2, 5, 1]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_50 : (((chunkList 10 62 [0, 2, 5, 1]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74_51 : (((chunkList 10 62 [0, 2, 5, 1]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_74 : (((permsInBallAux 4 0 62 (List.range 10)).drop 74).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 74).take 1 = [[0, 2, 5, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 52 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_74_0
    · exact ball11_pre_74_1
    · exact ball11_pre_74_2
    · exact ball11_pre_74_3
    · exact ball11_pre_74_4
    · exact ball11_pre_74_5
    · exact ball11_pre_74_6
    · exact ball11_pre_74_7
    · exact ball11_pre_74_8
    · exact ball11_pre_74_9
    · exact ball11_pre_74_10
    · exact ball11_pre_74_11
    · exact ball11_pre_74_12
    · exact ball11_pre_74_13
    · exact ball11_pre_74_14
    · exact ball11_pre_74_15
    · exact ball11_pre_74_16
    · exact ball11_pre_74_17
    · exact ball11_pre_74_18
    · exact ball11_pre_74_19
    · exact ball11_pre_74_20
    · exact ball11_pre_74_21
    · exact ball11_pre_74_22
    · exact ball11_pre_74_23
    · exact ball11_pre_74_24
    · exact ball11_pre_74_25
    · exact ball11_pre_74_26
    · exact ball11_pre_74_27
    · exact ball11_pre_74_28
    · exact ball11_pre_74_29
    · exact ball11_pre_74_30
    · exact ball11_pre_74_31
    · exact ball11_pre_74_32
    · exact ball11_pre_74_33
    · exact ball11_pre_74_34
    · exact ball11_pre_74_35
    · exact ball11_pre_74_36
    · exact ball11_pre_74_37
    · exact ball11_pre_74_38
    · exact ball11_pre_74_39
    · exact ball11_pre_74_40
    · exact ball11_pre_74_41
    · exact ball11_pre_74_42
    · exact ball11_pre_74_43
    · exact ball11_pre_74_44
    · exact ball11_pre_74_45
    · exact ball11_pre_74_46
    · exact ball11_pre_74_47
    · exact ball11_pre_74_48
    · exact ball11_pre_74_49
    · exact ball11_pre_74_50
    · exact ball11_pre_74_51
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_79_0 : (((chunkList 10 62 [0, 2, 5, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_79_1 : (((chunkList 10 62 [0, 2, 5, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_79 : (((permsInBallAux 4 0 62 (List.range 10)).drop 79).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 79).take 1 = [[0, 2, 5, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_79_0
    · exact ball11_pre_79_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_150 : (((permsInBallAux 4 0 62 (List.range 10)).drop 150).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_0 : (((chunkList 10 62 [0, 4, 2, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_1 : (((chunkList 10 62 [0, 4, 2, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_2 : (((chunkList 10 62 [0, 4, 2, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_3 : (((chunkList 10 62 [0, 4, 2, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_4 : (((chunkList 10 62 [0, 4, 2, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_5 : (((chunkList 10 62 [0, 4, 2, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_6 : (((chunkList 10 62 [0, 4, 2, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_7 : (((chunkList 10 62 [0, 4, 2, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_8 : (((chunkList 10 62 [0, 4, 2, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_9 : (((chunkList 10 62 [0, 4, 2, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_10 : (((chunkList 10 62 [0, 4, 2, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_11 : (((chunkList 10 62 [0, 4, 2, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_12 : (((chunkList 10 62 [0, 4, 2, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_13 : (((chunkList 10 62 [0, 4, 2, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_14 : (((chunkList 10 62 [0, 4, 2, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_15 : (((chunkList 10 62 [0, 4, 2, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_16 : (((chunkList 10 62 [0, 4, 2, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_17 : (((chunkList 10 62 [0, 4, 2, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_18 : (((chunkList 10 62 [0, 4, 2, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_19 : (((chunkList 10 62 [0, 4, 2, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_20 : (((chunkList 10 62 [0, 4, 2, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_21 : (((chunkList 10 62 [0, 4, 2, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_22 : (((chunkList 10 62 [0, 4, 2, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_23 : (((chunkList 10 62 [0, 4, 2, 3]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_24 : (((chunkList 10 62 [0, 4, 2, 3]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_25 : (((chunkList 10 62 [0, 4, 2, 3]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_26 : (((chunkList 10 62 [0, 4, 2, 3]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_27 : (((chunkList 10 62 [0, 4, 2, 3]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_28 : (((chunkList 10 62 [0, 4, 2, 3]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_29 : (((chunkList 10 62 [0, 4, 2, 3]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_30 : (((chunkList 10 62 [0, 4, 2, 3]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_31 : (((chunkList 10 62 [0, 4, 2, 3]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_32 : (((chunkList 10 62 [0, 4, 2, 3]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_33 : (((chunkList 10 62 [0, 4, 2, 3]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_34 : (((chunkList 10 62 [0, 4, 2, 3]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_35 : (((chunkList 10 62 [0, 4, 2, 3]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_36 : (((chunkList 10 62 [0, 4, 2, 3]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_37 : (((chunkList 10 62 [0, 4, 2, 3]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166_38 : (((chunkList 10 62 [0, 4, 2, 3]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_166 : (((permsInBallAux 4 0 62 (List.range 10)).drop 166).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 166).take 1 = [[0, 4, 2, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 39 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_166_0
    · exact ball11_pre_166_1
    · exact ball11_pre_166_2
    · exact ball11_pre_166_3
    · exact ball11_pre_166_4
    · exact ball11_pre_166_5
    · exact ball11_pre_166_6
    · exact ball11_pre_166_7
    · exact ball11_pre_166_8
    · exact ball11_pre_166_9
    · exact ball11_pre_166_10
    · exact ball11_pre_166_11
    · exact ball11_pre_166_12
    · exact ball11_pre_166_13
    · exact ball11_pre_166_14
    · exact ball11_pre_166_15
    · exact ball11_pre_166_16
    · exact ball11_pre_166_17
    · exact ball11_pre_166_18
    · exact ball11_pre_166_19
    · exact ball11_pre_166_20
    · exact ball11_pre_166_21
    · exact ball11_pre_166_22
    · exact ball11_pre_166_23
    · exact ball11_pre_166_24
    · exact ball11_pre_166_25
    · exact ball11_pre_166_26
    · exact ball11_pre_166_27
    · exact ball11_pre_166_28
    · exact ball11_pre_166_29
    · exact ball11_pre_166_30
    · exact ball11_pre_166_31
    · exact ball11_pre_166_32
    · exact ball11_pre_166_33
    · exact ball11_pre_166_34
    · exact ball11_pre_166_35
    · exact ball11_pre_166_36
    · exact ball11_pre_166_37
    · exact ball11_pre_166_38
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_0 : (((chunkList 10 62 [0, 4, 2, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_1 : (((chunkList 10 62 [0, 4, 2, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_2 : (((chunkList 10 62 [0, 4, 2, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_3 : (((chunkList 10 62 [0, 4, 2, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_4 : (((chunkList 10 62 [0, 4, 2, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_5 : (((chunkList 10 62 [0, 4, 2, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_6 : (((chunkList 10 62 [0, 4, 2, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_7 : (((chunkList 10 62 [0, 4, 2, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_8 : (((chunkList 10 62 [0, 4, 2, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_9 : (((chunkList 10 62 [0, 4, 2, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_10 : (((chunkList 10 62 [0, 4, 2, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_11 : (((chunkList 10 62 [0, 4, 2, 5]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_12 : (((chunkList 10 62 [0, 4, 2, 5]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_13 : (((chunkList 10 62 [0, 4, 2, 5]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_14 : (((chunkList 10 62 [0, 4, 2, 5]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_15 : (((chunkList 10 62 [0, 4, 2, 5]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_16 : (((chunkList 10 62 [0, 4, 2, 5]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_17 : (((chunkList 10 62 [0, 4, 2, 5]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_18 : (((chunkList 10 62 [0, 4, 2, 5]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_19 : (((chunkList 10 62 [0, 4, 2, 5]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_20 : (((chunkList 10 62 [0, 4, 2, 5]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_21 : (((chunkList 10 62 [0, 4, 2, 5]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167_22 : (((chunkList 10 62 [0, 4, 2, 5]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_167 : (((permsInBallAux 4 0 62 (List.range 10)).drop 167).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 167).take 1 = [[0, 4, 2, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 23 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_167_0
    · exact ball11_pre_167_1
    · exact ball11_pre_167_2
    · exact ball11_pre_167_3
    · exact ball11_pre_167_4
    · exact ball11_pre_167_5
    · exact ball11_pre_167_6
    · exact ball11_pre_167_7
    · exact ball11_pre_167_8
    · exact ball11_pre_167_9
    · exact ball11_pre_167_10
    · exact ball11_pre_167_11
    · exact ball11_pre_167_12
    · exact ball11_pre_167_13
    · exact ball11_pre_167_14
    · exact ball11_pre_167_15
    · exact ball11_pre_167_16
    · exact ball11_pre_167_17
    · exact ball11_pre_167_18
    · exact ball11_pre_167_19
    · exact ball11_pre_167_20
    · exact ball11_pre_167_21
    · exact ball11_pre_167_22
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_200 : (((permsInBallAux 4 0 62 (List.range 10)).drop 200).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_208 : (((permsInBallAux 4 0 62 (List.range 10)).drop 208).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_0 : (((chunkList 10 62 [0, 5, 4, 2]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_1 : (((chunkList 10 62 [0, 5, 4, 2]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_2 : (((chunkList 10 62 [0, 5, 4, 2]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_3 : (((chunkList 10 62 [0, 5, 4, 2]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_4 : (((chunkList 10 62 [0, 5, 4, 2]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_5 : (((chunkList 10 62 [0, 5, 4, 2]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_6 : (((chunkList 10 62 [0, 5, 4, 2]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_7 : (((chunkList 10 62 [0, 5, 4, 2]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_8 : (((chunkList 10 62 [0, 5, 4, 2]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_9 : (((chunkList 10 62 [0, 5, 4, 2]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_10 : (((chunkList 10 62 [0, 5, 4, 2]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_11 : (((chunkList 10 62 [0, 5, 4, 2]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_12 : (((chunkList 10 62 [0, 5, 4, 2]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_13 : (((chunkList 10 62 [0, 5, 4, 2]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_14 : (((chunkList 10 62 [0, 5, 4, 2]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231_15 : (((chunkList 10 62 [0, 5, 4, 2]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_231 : (((permsInBallAux 4 0 62 (List.range 10)).drop 231).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 231).take 1 = [[0, 5, 4, 2]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 16 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_231_0
    · exact ball11_pre_231_1
    · exact ball11_pre_231_2
    · exact ball11_pre_231_3
    · exact ball11_pre_231_4
    · exact ball11_pre_231_5
    · exact ball11_pre_231_6
    · exact ball11_pre_231_7
    · exact ball11_pre_231_8
    · exact ball11_pre_231_9
    · exact ball11_pre_231_10
    · exact ball11_pre_231_11
    · exact ball11_pre_231_12
    · exact ball11_pre_231_13
    · exact ball11_pre_231_14
    · exact ball11_pre_231_15
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_273 : (((permsInBallAux 4 0 62 (List.range 10)).drop 273).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_308 : (((permsInBallAux 4 0 62 (List.range 10)).drop 308).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_321 : (((permsInBallAux 4 0 62 (List.range 10)).drop 321).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_0 : (((chunkList 10 62 [1, 0, 2, 7]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_1 : (((chunkList 10 62 [1, 0, 2, 7]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_2 : (((chunkList 10 62 [1, 0, 2, 7]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_3 : (((chunkList 10 62 [1, 0, 2, 7]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_4 : (((chunkList 10 62 [1, 0, 2, 7]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_5 : (((chunkList 10 62 [1, 0, 2, 7]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_6 : (((chunkList 10 62 [1, 0, 2, 7]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_7 : (((chunkList 10 62 [1, 0, 2, 7]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_8 : (((chunkList 10 62 [1, 0, 2, 7]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_9 : (((chunkList 10 62 [1, 0, 2, 7]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_10 : (((chunkList 10 62 [1, 0, 2, 7]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_11 : (((chunkList 10 62 [1, 0, 2, 7]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_12 : (((chunkList 10 62 [1, 0, 2, 7]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_13 : (((chunkList 10 62 [1, 0, 2, 7]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_14 : (((chunkList 10 62 [1, 0, 2, 7]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_15 : (((chunkList 10 62 [1, 0, 2, 7]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_16 : (((chunkList 10 62 [1, 0, 2, 7]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_17 : (((chunkList 10 62 [1, 0, 2, 7]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_18 : (((chunkList 10 62 [1, 0, 2, 7]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_19 : (((chunkList 10 62 [1, 0, 2, 7]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_20 : (((chunkList 10 62 [1, 0, 2, 7]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_21 : (((chunkList 10 62 [1, 0, 2, 7]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_22 : (((chunkList 10 62 [1, 0, 2, 7]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_23 : (((chunkList 10 62 [1, 0, 2, 7]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_24 : (((chunkList 10 62 [1, 0, 2, 7]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_25 : (((chunkList 10 62 [1, 0, 2, 7]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_26 : (((chunkList 10 62 [1, 0, 2, 7]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_27 : (((chunkList 10 62 [1, 0, 2, 7]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_28 : (((chunkList 10 62 [1, 0, 2, 7]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_29 : (((chunkList 10 62 [1, 0, 2, 7]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_30 : (((chunkList 10 62 [1, 0, 2, 7]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_31 : (((chunkList 10 62 [1, 0, 2, 7]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_32 : (((chunkList 10 62 [1, 0, 2, 7]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_33 : (((chunkList 10 62 [1, 0, 2, 7]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_34 : (((chunkList 10 62 [1, 0, 2, 7]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_35 : (((chunkList 10 62 [1, 0, 2, 7]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_36 : (((chunkList 10 62 [1, 0, 2, 7]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_37 : (((chunkList 10 62 [1, 0, 2, 7]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_38 : (((chunkList 10 62 [1, 0, 2, 7]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_39 : (((chunkList 10 62 [1, 0, 2, 7]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_40 : (((chunkList 10 62 [1, 0, 2, 7]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355_41 : (((chunkList 10 62 [1, 0, 2, 7]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_355 : (((permsInBallAux 4 0 62 (List.range 10)).drop 355).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 355).take 1 = [[1, 0, 2, 7]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 42 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_355_0
    · exact ball11_pre_355_1
    · exact ball11_pre_355_2
    · exact ball11_pre_355_3
    · exact ball11_pre_355_4
    · exact ball11_pre_355_5
    · exact ball11_pre_355_6
    · exact ball11_pre_355_7
    · exact ball11_pre_355_8
    · exact ball11_pre_355_9
    · exact ball11_pre_355_10
    · exact ball11_pre_355_11
    · exact ball11_pre_355_12
    · exact ball11_pre_355_13
    · exact ball11_pre_355_14
    · exact ball11_pre_355_15
    · exact ball11_pre_355_16
    · exact ball11_pre_355_17
    · exact ball11_pre_355_18
    · exact ball11_pre_355_19
    · exact ball11_pre_355_20
    · exact ball11_pre_355_21
    · exact ball11_pre_355_22
    · exact ball11_pre_355_23
    · exact ball11_pre_355_24
    · exact ball11_pre_355_25
    · exact ball11_pre_355_26
    · exact ball11_pre_355_27
    · exact ball11_pre_355_28
    · exact ball11_pre_355_29
    · exact ball11_pre_355_30
    · exact ball11_pre_355_31
    · exact ball11_pre_355_32
    · exact ball11_pre_355_33
    · exact ball11_pre_355_34
    · exact ball11_pre_355_35
    · exact ball11_pre_355_36
    · exact ball11_pre_355_37
    · exact ball11_pre_355_38
    · exact ball11_pre_355_39
    · exact ball11_pre_355_40
    · exact ball11_pre_355_41
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_385 : (((permsInBallAux 4 0 62 (List.range 10)).drop 385).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_0 : (((chunkList 10 62 [1, 0, 7, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_1 : (((chunkList 10 62 [1, 0, 7, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_2 : (((chunkList 10 62 [1, 0, 7, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_3 : (((chunkList 10 62 [1, 0, 7, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_4 : (((chunkList 10 62 [1, 0, 7, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_5 : (((chunkList 10 62 [1, 0, 7, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_6 : (((chunkList 10 62 [1, 0, 7, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_7 : (((chunkList 10 62 [1, 0, 7, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389_8 : (((chunkList 10 62 [1, 0, 7, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_389 : (((permsInBallAux 4 0 62 (List.range 10)).drop 389).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 389).take 1 = [[1, 0, 7, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 9 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_389_0
    · exact ball11_pre_389_1
    · exact ball11_pre_389_2
    · exact ball11_pre_389_3
    · exact ball11_pre_389_4
    · exact ball11_pre_389_5
    · exact ball11_pre_389_6
    · exact ball11_pre_389_7
    · exact ball11_pre_389_8
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_390_0 : (((chunkList 10 62 [1, 0, 7, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_390_1 : (((chunkList 10 62 [1, 0, 7, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_390_2 : (((chunkList 10 62 [1, 0, 7, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_390_3 : (((chunkList 10 62 [1, 0, 7, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_390 : (((permsInBallAux 4 0 62 (List.range 10)).drop 390).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 390).take 1 = [[1, 0, 7, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_390_0
    · exact ball11_pre_390_1
    · exact ball11_pre_390_2
    · exact ball11_pre_390_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_487 : (((permsInBallAux 4 0 62 (List.range 10)).drop 487).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_544 : (((permsInBallAux 4 0 62 (List.range 10)).drop 544).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_584 : (((permsInBallAux 4 0 62 (List.range 10)).drop 584).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_589 : (((permsInBallAux 4 0 62 (List.range 10)).drop 589).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_631 : (((permsInBallAux 4 0 62 (List.range 10)).drop 631).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_665 : (((permsInBallAux 4 0 62 (List.range 10)).drop 665).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_725 : (((permsInBallAux 4 0 62 (List.range 10)).drop 725).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_731 : (((permsInBallAux 4 0 62 (List.range 10)).drop 731).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_0 : (((chunkList 10 62 [2, 1, 3, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_1 : (((chunkList 10 62 [2, 1, 3, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_2 : (((chunkList 10 62 [2, 1, 3, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_3 : (((chunkList 10 62 [2, 1, 3, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_4 : (((chunkList 10 62 [2, 1, 3, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_5 : (((chunkList 10 62 [2, 1, 3, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_6 : (((chunkList 10 62 [2, 1, 3, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_7 : (((chunkList 10 62 [2, 1, 3, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_8 : (((chunkList 10 62 [2, 1, 3, 0]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_9 : (((chunkList 10 62 [2, 1, 3, 0]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_10 : (((chunkList 10 62 [2, 1, 3, 0]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_11 : (((chunkList 10 62 [2, 1, 3, 0]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_12 : (((chunkList 10 62 [2, 1, 3, 0]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_13 : (((chunkList 10 62 [2, 1, 3, 0]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_14 : (((chunkList 10 62 [2, 1, 3, 0]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_15 : (((chunkList 10 62 [2, 1, 3, 0]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_16 : (((chunkList 10 62 [2, 1, 3, 0]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_17 : (((chunkList 10 62 [2, 1, 3, 0]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_18 : (((chunkList 10 62 [2, 1, 3, 0]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_19 : (((chunkList 10 62 [2, 1, 3, 0]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_20 : (((chunkList 10 62 [2, 1, 3, 0]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_21 : (((chunkList 10 62 [2, 1, 3, 0]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_22 : (((chunkList 10 62 [2, 1, 3, 0]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_23 : (((chunkList 10 62 [2, 1, 3, 0]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_24 : (((chunkList 10 62 [2, 1, 3, 0]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_25 : (((chunkList 10 62 [2, 1, 3, 0]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_26 : (((chunkList 10 62 [2, 1, 3, 0]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_27 : (((chunkList 10 62 [2, 1, 3, 0]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_28 : (((chunkList 10 62 [2, 1, 3, 0]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_29 : (((chunkList 10 62 [2, 1, 3, 0]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_30 : (((chunkList 10 62 [2, 1, 3, 0]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_31 : (((chunkList 10 62 [2, 1, 3, 0]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_32 : (((chunkList 10 62 [2, 1, 3, 0]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_33 : (((chunkList 10 62 [2, 1, 3, 0]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_34 : (((chunkList 10 62 [2, 1, 3, 0]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_35 : (((chunkList 10 62 [2, 1, 3, 0]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_36 : (((chunkList 10 62 [2, 1, 3, 0]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_37 : (((chunkList 10 62 [2, 1, 3, 0]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_38 : (((chunkList 10 62 [2, 1, 3, 0]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_39 : (((chunkList 10 62 [2, 1, 3, 0]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_40 : (((chunkList 10 62 [2, 1, 3, 0]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_41 : (((chunkList 10 62 [2, 1, 3, 0]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_42 : (((chunkList 10 62 [2, 1, 3, 0]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_43 : (((chunkList 10 62 [2, 1, 3, 0]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_44 : (((chunkList 10 62 [2, 1, 3, 0]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_45 : (((chunkList 10 62 [2, 1, 3, 0]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_46 : (((chunkList 10 62 [2, 1, 3, 0]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_47 : (((chunkList 10 62 [2, 1, 3, 0]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_48 : (((chunkList 10 62 [2, 1, 3, 0]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_49 : (((chunkList 10 62 [2, 1, 3, 0]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_50 : (((chunkList 10 62 [2, 1, 3, 0]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_51 : (((chunkList 10 62 [2, 1, 3, 0]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_52 : (((chunkList 10 62 [2, 1, 3, 0]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_53 : (((chunkList 10 62 [2, 1, 3, 0]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_54 : (((chunkList 10 62 [2, 1, 3, 0]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_55 : (((chunkList 10 62 [2, 1, 3, 0]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_56 : (((chunkList 10 62 [2, 1, 3, 0]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_57 : (((chunkList 10 62 [2, 1, 3, 0]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_58 : (((chunkList 10 62 [2, 1, 3, 0]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_59 : (((chunkList 10 62 [2, 1, 3, 0]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_60 : (((chunkList 10 62 [2, 1, 3, 0]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_61 : (((chunkList 10 62 [2, 1, 3, 0]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_62 : (((chunkList 10 62 [2, 1, 3, 0]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_63 : (((chunkList 10 62 [2, 1, 3, 0]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_64 : (((chunkList 10 62 [2, 1, 3, 0]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_65 : (((chunkList 10 62 [2, 1, 3, 0]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_66 : (((chunkList 10 62 [2, 1, 3, 0]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_67 : (((chunkList 10 62 [2, 1, 3, 0]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_68 : (((chunkList 10 62 [2, 1, 3, 0]).drop (68 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_69 : (((chunkList 10 62 [2, 1, 3, 0]).drop (69 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_70 : (((chunkList 10 62 [2, 1, 3, 0]).drop (70 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744_71 : (((chunkList 10 62 [2, 1, 3, 0]).drop (71 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_744 : (((permsInBallAux 4 0 62 (List.range 10)).drop 744).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 744).take 1 = [[2, 1, 3, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 72 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_744_0
    · exact ball11_pre_744_1
    · exact ball11_pre_744_2
    · exact ball11_pre_744_3
    · exact ball11_pre_744_4
    · exact ball11_pre_744_5
    · exact ball11_pre_744_6
    · exact ball11_pre_744_7
    · exact ball11_pre_744_8
    · exact ball11_pre_744_9
    · exact ball11_pre_744_10
    · exact ball11_pre_744_11
    · exact ball11_pre_744_12
    · exact ball11_pre_744_13
    · exact ball11_pre_744_14
    · exact ball11_pre_744_15
    · exact ball11_pre_744_16
    · exact ball11_pre_744_17
    · exact ball11_pre_744_18
    · exact ball11_pre_744_19
    · exact ball11_pre_744_20
    · exact ball11_pre_744_21
    · exact ball11_pre_744_22
    · exact ball11_pre_744_23
    · exact ball11_pre_744_24
    · exact ball11_pre_744_25
    · exact ball11_pre_744_26
    · exact ball11_pre_744_27
    · exact ball11_pre_744_28
    · exact ball11_pre_744_29
    · exact ball11_pre_744_30
    · exact ball11_pre_744_31
    · exact ball11_pre_744_32
    · exact ball11_pre_744_33
    · exact ball11_pre_744_34
    · exact ball11_pre_744_35
    · exact ball11_pre_744_36
    · exact ball11_pre_744_37
    · exact ball11_pre_744_38
    · exact ball11_pre_744_39
    · exact ball11_pre_744_40
    · exact ball11_pre_744_41
    · exact ball11_pre_744_42
    · exact ball11_pre_744_43
    · exact ball11_pre_744_44
    · exact ball11_pre_744_45
    · exact ball11_pre_744_46
    · exact ball11_pre_744_47
    · exact ball11_pre_744_48
    · exact ball11_pre_744_49
    · exact ball11_pre_744_50
    · exact ball11_pre_744_51
    · exact ball11_pre_744_52
    · exact ball11_pre_744_53
    · exact ball11_pre_744_54
    · exact ball11_pre_744_55
    · exact ball11_pre_744_56
    · exact ball11_pre_744_57
    · exact ball11_pre_744_58
    · exact ball11_pre_744_59
    · exact ball11_pre_744_60
    · exact ball11_pre_744_61
    · exact ball11_pre_744_62
    · exact ball11_pre_744_63
    · exact ball11_pre_744_64
    · exact ball11_pre_744_65
    · exact ball11_pre_744_66
    · exact ball11_pre_744_67
    · exact ball11_pre_744_68
    · exact ball11_pre_744_69
    · exact ball11_pre_744_70
    · exact ball11_pre_744_71
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_0 : (((chunkList 10 62 [2, 1, 3, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_1 : (((chunkList 10 62 [2, 1, 3, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_2 : (((chunkList 10 62 [2, 1, 3, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_3 : (((chunkList 10 62 [2, 1, 3, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_4 : (((chunkList 10 62 [2, 1, 3, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_5 : (((chunkList 10 62 [2, 1, 3, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_6 : (((chunkList 10 62 [2, 1, 3, 4]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_7 : (((chunkList 10 62 [2, 1, 3, 4]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_8 : (((chunkList 10 62 [2, 1, 3, 4]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_9 : (((chunkList 10 62 [2, 1, 3, 4]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_10 : (((chunkList 10 62 [2, 1, 3, 4]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_11 : (((chunkList 10 62 [2, 1, 3, 4]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_12 : (((chunkList 10 62 [2, 1, 3, 4]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_13 : (((chunkList 10 62 [2, 1, 3, 4]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_14 : (((chunkList 10 62 [2, 1, 3, 4]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_15 : (((chunkList 10 62 [2, 1, 3, 4]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_16 : (((chunkList 10 62 [2, 1, 3, 4]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_17 : (((chunkList 10 62 [2, 1, 3, 4]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_18 : (((chunkList 10 62 [2, 1, 3, 4]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_19 : (((chunkList 10 62 [2, 1, 3, 4]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_20 : (((chunkList 10 62 [2, 1, 3, 4]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_21 : (((chunkList 10 62 [2, 1, 3, 4]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_22 : (((chunkList 10 62 [2, 1, 3, 4]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_23 : (((chunkList 10 62 [2, 1, 3, 4]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_24 : (((chunkList 10 62 [2, 1, 3, 4]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_25 : (((chunkList 10 62 [2, 1, 3, 4]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_26 : (((chunkList 10 62 [2, 1, 3, 4]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_27 : (((chunkList 10 62 [2, 1, 3, 4]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_28 : (((chunkList 10 62 [2, 1, 3, 4]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_29 : (((chunkList 10 62 [2, 1, 3, 4]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745_30 : (((chunkList 10 62 [2, 1, 3, 4]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_745 : (((permsInBallAux 4 0 62 (List.range 10)).drop 745).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 745).take 1 = [[2, 1, 3, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 31 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_745_0
    · exact ball11_pre_745_1
    · exact ball11_pre_745_2
    · exact ball11_pre_745_3
    · exact ball11_pre_745_4
    · exact ball11_pre_745_5
    · exact ball11_pre_745_6
    · exact ball11_pre_745_7
    · exact ball11_pre_745_8
    · exact ball11_pre_745_9
    · exact ball11_pre_745_10
    · exact ball11_pre_745_11
    · exact ball11_pre_745_12
    · exact ball11_pre_745_13
    · exact ball11_pre_745_14
    · exact ball11_pre_745_15
    · exact ball11_pre_745_16
    · exact ball11_pre_745_17
    · exact ball11_pre_745_18
    · exact ball11_pre_745_19
    · exact ball11_pre_745_20
    · exact ball11_pre_745_21
    · exact ball11_pre_745_22
    · exact ball11_pre_745_23
    · exact ball11_pre_745_24
    · exact ball11_pre_745_25
    · exact ball11_pre_745_26
    · exact ball11_pre_745_27
    · exact ball11_pre_745_28
    · exact ball11_pre_745_29
    · exact ball11_pre_745_30
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768_0 : (((chunkList 10 62 [2, 1, 6, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768_1 : (((chunkList 10 62 [2, 1, 6, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768_2 : (((chunkList 10 62 [2, 1, 6, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768_3 : (((chunkList 10 62 [2, 1, 6, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768_4 : (((chunkList 10 62 [2, 1, 6, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_768 : (((permsInBallAux 4 0 62 (List.range 10)).drop 768).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 768).take 1 = [[2, 1, 6, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_768_0
    · exact ball11_pre_768_1
    · exact ball11_pre_768_2
    · exact ball11_pre_768_3
    · exact ball11_pre_768_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_0 : (((chunkList 10 62 [2, 3, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_1 : (((chunkList 10 62 [2, 3, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_2 : (((chunkList 10 62 [2, 3, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_3 : (((chunkList 10 62 [2, 3, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_4 : (((chunkList 10 62 [2, 3, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_5 : (((chunkList 10 62 [2, 3, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_6 : (((chunkList 10 62 [2, 3, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_7 : (((chunkList 10 62 [2, 3, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_8 : (((chunkList 10 62 [2, 3, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_9 : (((chunkList 10 62 [2, 3, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_10 : (((chunkList 10 62 [2, 3, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_11 : (((chunkList 10 62 [2, 3, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_12 : (((chunkList 10 62 [2, 3, 0, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_13 : (((chunkList 10 62 [2, 3, 0, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_14 : (((chunkList 10 62 [2, 3, 0, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_15 : (((chunkList 10 62 [2, 3, 0, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_16 : (((chunkList 10 62 [2, 3, 0, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_17 : (((chunkList 10 62 [2, 3, 0, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_18 : (((chunkList 10 62 [2, 3, 0, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_19 : (((chunkList 10 62 [2, 3, 0, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_20 : (((chunkList 10 62 [2, 3, 0, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_21 : (((chunkList 10 62 [2, 3, 0, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_22 : (((chunkList 10 62 [2, 3, 0, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_23 : (((chunkList 10 62 [2, 3, 0, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_24 : (((chunkList 10 62 [2, 3, 0, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_25 : (((chunkList 10 62 [2, 3, 0, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_26 : (((chunkList 10 62 [2, 3, 0, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_27 : (((chunkList 10 62 [2, 3, 0, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_28 : (((chunkList 10 62 [2, 3, 0, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_29 : (((chunkList 10 62 [2, 3, 0, 1]).drop (29 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_30 : (((chunkList 10 62 [2, 3, 0, 1]).drop (30 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_31 : (((chunkList 10 62 [2, 3, 0, 1]).drop (31 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_32 : (((chunkList 10 62 [2, 3, 0, 1]).drop (32 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_33 : (((chunkList 10 62 [2, 3, 0, 1]).drop (33 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_34 : (((chunkList 10 62 [2, 3, 0, 1]).drop (34 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_35 : (((chunkList 10 62 [2, 3, 0, 1]).drop (35 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_36 : (((chunkList 10 62 [2, 3, 0, 1]).drop (36 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_37 : (((chunkList 10 62 [2, 3, 0, 1]).drop (37 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_38 : (((chunkList 10 62 [2, 3, 0, 1]).drop (38 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_39 : (((chunkList 10 62 [2, 3, 0, 1]).drop (39 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_40 : (((chunkList 10 62 [2, 3, 0, 1]).drop (40 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_41 : (((chunkList 10 62 [2, 3, 0, 1]).drop (41 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_42 : (((chunkList 10 62 [2, 3, 0, 1]).drop (42 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_43 : (((chunkList 10 62 [2, 3, 0, 1]).drop (43 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_44 : (((chunkList 10 62 [2, 3, 0, 1]).drop (44 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_45 : (((chunkList 10 62 [2, 3, 0, 1]).drop (45 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_46 : (((chunkList 10 62 [2, 3, 0, 1]).drop (46 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_47 : (((chunkList 10 62 [2, 3, 0, 1]).drop (47 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_48 : (((chunkList 10 62 [2, 3, 0, 1]).drop (48 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_49 : (((chunkList 10 62 [2, 3, 0, 1]).drop (49 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_50 : (((chunkList 10 62 [2, 3, 0, 1]).drop (50 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_51 : (((chunkList 10 62 [2, 3, 0, 1]).drop (51 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_52 : (((chunkList 10 62 [2, 3, 0, 1]).drop (52 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_53 : (((chunkList 10 62 [2, 3, 0, 1]).drop (53 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_54 : (((chunkList 10 62 [2, 3, 0, 1]).drop (54 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_55 : (((chunkList 10 62 [2, 3, 0, 1]).drop (55 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_56 : (((chunkList 10 62 [2, 3, 0, 1]).drop (56 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_57 : (((chunkList 10 62 [2, 3, 0, 1]).drop (57 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_58 : (((chunkList 10 62 [2, 3, 0, 1]).drop (58 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_59 : (((chunkList 10 62 [2, 3, 0, 1]).drop (59 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_60 : (((chunkList 10 62 [2, 3, 0, 1]).drop (60 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_61 : (((chunkList 10 62 [2, 3, 0, 1]).drop (61 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_62 : (((chunkList 10 62 [2, 3, 0, 1]).drop (62 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_63 : (((chunkList 10 62 [2, 3, 0, 1]).drop (63 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_64 : (((chunkList 10 62 [2, 3, 0, 1]).drop (64 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_65 : (((chunkList 10 62 [2, 3, 0, 1]).drop (65 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_66 : (((chunkList 10 62 [2, 3, 0, 1]).drop (66 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789_67 : (((chunkList 10 62 [2, 3, 0, 1]).drop (67 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_789 : (((permsInBallAux 4 0 62 (List.range 10)).drop 789).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 789).take 1 = [[2, 3, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 68 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_789_0
    · exact ball11_pre_789_1
    · exact ball11_pre_789_2
    · exact ball11_pre_789_3
    · exact ball11_pre_789_4
    · exact ball11_pre_789_5
    · exact ball11_pre_789_6
    · exact ball11_pre_789_7
    · exact ball11_pre_789_8
    · exact ball11_pre_789_9
    · exact ball11_pre_789_10
    · exact ball11_pre_789_11
    · exact ball11_pre_789_12
    · exact ball11_pre_789_13
    · exact ball11_pre_789_14
    · exact ball11_pre_789_15
    · exact ball11_pre_789_16
    · exact ball11_pre_789_17
    · exact ball11_pre_789_18
    · exact ball11_pre_789_19
    · exact ball11_pre_789_20
    · exact ball11_pre_789_21
    · exact ball11_pre_789_22
    · exact ball11_pre_789_23
    · exact ball11_pre_789_24
    · exact ball11_pre_789_25
    · exact ball11_pre_789_26
    · exact ball11_pre_789_27
    · exact ball11_pre_789_28
    · exact ball11_pre_789_29
    · exact ball11_pre_789_30
    · exact ball11_pre_789_31
    · exact ball11_pre_789_32
    · exact ball11_pre_789_33
    · exact ball11_pre_789_34
    · exact ball11_pre_789_35
    · exact ball11_pre_789_36
    · exact ball11_pre_789_37
    · exact ball11_pre_789_38
    · exact ball11_pre_789_39
    · exact ball11_pre_789_40
    · exact ball11_pre_789_41
    · exact ball11_pre_789_42
    · exact ball11_pre_789_43
    · exact ball11_pre_789_44
    · exact ball11_pre_789_45
    · exact ball11_pre_789_46
    · exact ball11_pre_789_47
    · exact ball11_pre_789_48
    · exact ball11_pre_789_49
    · exact ball11_pre_789_50
    · exact ball11_pre_789_51
    · exact ball11_pre_789_52
    · exact ball11_pre_789_53
    · exact ball11_pre_789_54
    · exact ball11_pre_789_55
    · exact ball11_pre_789_56
    · exact ball11_pre_789_57
    · exact ball11_pre_789_58
    · exact ball11_pre_789_59
    · exact ball11_pre_789_60
    · exact ball11_pre_789_61
    · exact ball11_pre_789_62
    · exact ball11_pre_789_63
    · exact ball11_pre_789_64
    · exact ball11_pre_789_65
    · exact ball11_pre_789_66
    · exact ball11_pre_789_67
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_808 : (((permsInBallAux 4 0 62 (List.range 10)).drop 808).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_857 : (((permsInBallAux 4 0 62 (List.range 10)).drop 857).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_0 : (((chunkList 10 62 [2, 5, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_1 : (((chunkList 10 62 [2, 5, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_2 : (((chunkList 10 62 [2, 5, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_3 : (((chunkList 10 62 [2, 5, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_4 : (((chunkList 10 62 [2, 5, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_5 : (((chunkList 10 62 [2, 5, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_6 : (((chunkList 10 62 [2, 5, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_7 : (((chunkList 10 62 [2, 5, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_8 : (((chunkList 10 62 [2, 5, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_9 : (((chunkList 10 62 [2, 5, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_10 : (((chunkList 10 62 [2, 5, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_11 : (((chunkList 10 62 [2, 5, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_12 : (((chunkList 10 62 [2, 5, 0, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_13 : (((chunkList 10 62 [2, 5, 0, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_14 : (((chunkList 10 62 [2, 5, 0, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_15 : (((chunkList 10 62 [2, 5, 0, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_16 : (((chunkList 10 62 [2, 5, 0, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_17 : (((chunkList 10 62 [2, 5, 0, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_18 : (((chunkList 10 62 [2, 5, 0, 1]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_19 : (((chunkList 10 62 [2, 5, 0, 1]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_20 : (((chunkList 10 62 [2, 5, 0, 1]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_21 : (((chunkList 10 62 [2, 5, 0, 1]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_22 : (((chunkList 10 62 [2, 5, 0, 1]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_23 : (((chunkList 10 62 [2, 5, 0, 1]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_24 : (((chunkList 10 62 [2, 5, 0, 1]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_25 : (((chunkList 10 62 [2, 5, 0, 1]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_26 : (((chunkList 10 62 [2, 5, 0, 1]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_27 : (((chunkList 10 62 [2, 5, 0, 1]).drop (27 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884_28 : (((chunkList 10 62 [2, 5, 0, 1]).drop (28 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_884 : (((permsInBallAux 4 0 62 (List.range 10)).drop 884).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 884).take 1 = [[2, 5, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 29 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_884_0
    · exact ball11_pre_884_1
    · exact ball11_pre_884_2
    · exact ball11_pre_884_3
    · exact ball11_pre_884_4
    · exact ball11_pre_884_5
    · exact ball11_pre_884_6
    · exact ball11_pre_884_7
    · exact ball11_pre_884_8
    · exact ball11_pre_884_9
    · exact ball11_pre_884_10
    · exact ball11_pre_884_11
    · exact ball11_pre_884_12
    · exact ball11_pre_884_13
    · exact ball11_pre_884_14
    · exact ball11_pre_884_15
    · exact ball11_pre_884_16
    · exact ball11_pre_884_17
    · exact ball11_pre_884_18
    · exact ball11_pre_884_19
    · exact ball11_pre_884_20
    · exact ball11_pre_884_21
    · exact ball11_pre_884_22
    · exact ball11_pre_884_23
    · exact ball11_pre_884_24
    · exact ball11_pre_884_25
    · exact ball11_pre_884_26
    · exact ball11_pre_884_27
    · exact ball11_pre_884_28
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_901 : (((permsInBallAux 4 0 62 (List.range 10)).drop 901).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_934_0 : (((chunkList 10 62 [2, 6, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_934_1 : (((chunkList 10 62 [2, 6, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_934_2 : (((chunkList 10 62 [2, 6, 1, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_934 : (((permsInBallAux 4 0 62 (List.range 10)).drop 934).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 934).take 1 = [[2, 6, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 3 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_934_0
    · exact ball11_pre_934_1
    · exact ball11_pre_934_2
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_937 : (((permsInBallAux 4 0 62 (List.range 10)).drop 937).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_971 : (((permsInBallAux 4 0 62 (List.range 10)).drop 971).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_995 : (((permsInBallAux 4 0 62 (List.range 10)).drop 995).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_0 : (((chunkList 10 62 [3, 1, 0, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_1 : (((chunkList 10 62 [3, 1, 0, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_2 : (((chunkList 10 62 [3, 1, 0, 6]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_3 : (((chunkList 10 62 [3, 1, 0, 6]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_4 : (((chunkList 10 62 [3, 1, 0, 6]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_5 : (((chunkList 10 62 [3, 1, 0, 6]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_6 : (((chunkList 10 62 [3, 1, 0, 6]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_7 : (((chunkList 10 62 [3, 1, 0, 6]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_8 : (((chunkList 10 62 [3, 1, 0, 6]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_9 : (((chunkList 10 62 [3, 1, 0, 6]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_10 : (((chunkList 10 62 [3, 1, 0, 6]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_11 : (((chunkList 10 62 [3, 1, 0, 6]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_12 : (((chunkList 10 62 [3, 1, 0, 6]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_13 : (((chunkList 10 62 [3, 1, 0, 6]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_14 : (((chunkList 10 62 [3, 1, 0, 6]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_15 : (((chunkList 10 62 [3, 1, 0, 6]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_16 : (((chunkList 10 62 [3, 1, 0, 6]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_17 : (((chunkList 10 62 [3, 1, 0, 6]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_18 : (((chunkList 10 62 [3, 1, 0, 6]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_19 : (((chunkList 10 62 [3, 1, 0, 6]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_20 : (((chunkList 10 62 [3, 1, 0, 6]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_21 : (((chunkList 10 62 [3, 1, 0, 6]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_22 : (((chunkList 10 62 [3, 1, 0, 6]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_23 : (((chunkList 10 62 [3, 1, 0, 6]).drop (23 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_24 : (((chunkList 10 62 [3, 1, 0, 6]).drop (24 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_25 : (((chunkList 10 62 [3, 1, 0, 6]).drop (25 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054_26 : (((chunkList 10 62 [3, 1, 0, 6]).drop (26 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1054 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1054).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1054).take 1 = [[3, 1, 0, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 27 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1054_0
    · exact ball11_pre_1054_1
    · exact ball11_pre_1054_2
    · exact ball11_pre_1054_3
    · exact ball11_pre_1054_4
    · exact ball11_pre_1054_5
    · exact ball11_pre_1054_6
    · exact ball11_pre_1054_7
    · exact ball11_pre_1054_8
    · exact ball11_pre_1054_9
    · exact ball11_pre_1054_10
    · exact ball11_pre_1054_11
    · exact ball11_pre_1054_12
    · exact ball11_pre_1054_13
    · exact ball11_pre_1054_14
    · exact ball11_pre_1054_15
    · exact ball11_pre_1054_16
    · exact ball11_pre_1054_17
    · exact ball11_pre_1054_18
    · exact ball11_pre_1054_19
    · exact ball11_pre_1054_20
    · exact ball11_pre_1054_21
    · exact ball11_pre_1054_22
    · exact ball11_pre_1054_23
    · exact ball11_pre_1054_24
    · exact ball11_pre_1054_25
    · exact ball11_pre_1054_26
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1057_0 : (((chunkList 10 62 [3, 1, 0, 9]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1057_1 : (((chunkList 10 62 [3, 1, 0, 9]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1057 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1057).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1057).take 1 = [[3, 1, 0, 9]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1057_0
    · exact ball11_pre_1057_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1063_0 : (((chunkList 10 62 [3, 1, 2, 8]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1063_1 : (((chunkList 10 62 [3, 1, 2, 8]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1063 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1063).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1063).take 1 = [[3, 1, 2, 8]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1063_0
    · exact ball11_pre_1063_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1076 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1076).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1124_0 : (((chunkList 10 62 [3, 2, 5, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1124_1 : (((chunkList 10 62 [3, 2, 5, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1124_2 : (((chunkList 10 62 [3, 2, 5, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1124_3 : (((chunkList 10 62 [3, 2, 5, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1124 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1124).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1124).take 1 = [[3, 2, 5, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 4 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1124_0
    · exact ball11_pre_1124_1
    · exact ball11_pre_1124_2
    · exact ball11_pre_1124_3
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1127 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1127).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1173 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1173).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1208 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1208).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1212 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1212).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_0 : (((chunkList 10 62 [3, 6, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_1 : (((chunkList 10 62 [3, 6, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_2 : (((chunkList 10 62 [3, 6, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_3 : (((chunkList 10 62 [3, 6, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_4 : (((chunkList 10 62 [3, 6, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_5 : (((chunkList 10 62 [3, 6, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228_6 : (((chunkList 10 62 [3, 6, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1228 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1228).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1228).take 1 = [[3, 6, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 7 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1228_0
    · exact ball11_pre_1228_1
    · exact ball11_pre_1228_2
    · exact ball11_pre_1228_3
    · exact ball11_pre_1228_4
    · exact ball11_pre_1228_5
    · exact ball11_pre_1228_6
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1243 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1243).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1270 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1270).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_0 : (((chunkList 10 62 [4, 0, 3, 5]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_1 : (((chunkList 10 62 [4, 0, 3, 5]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_2 : (((chunkList 10 62 [4, 0, 3, 5]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_3 : (((chunkList 10 62 [4, 0, 3, 5]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_4 : (((chunkList 10 62 [4, 0, 3, 5]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_5 : (((chunkList 10 62 [4, 0, 3, 5]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_6 : (((chunkList 10 62 [4, 0, 3, 5]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_7 : (((chunkList 10 62 [4, 0, 3, 5]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_8 : (((chunkList 10 62 [4, 0, 3, 5]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_9 : (((chunkList 10 62 [4, 0, 3, 5]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303_10 : (((chunkList 10 62 [4, 0, 3, 5]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1303 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1303).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1303).take 1 = [[4, 0, 3, 5]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 11 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1303_0
    · exact ball11_pre_1303_1
    · exact ball11_pre_1303_2
    · exact ball11_pre_1303_3
    · exact ball11_pre_1303_4
    · exact ball11_pre_1303_5
    · exact ball11_pre_1303_6
    · exact ball11_pre_1303_7
    · exact ball11_pre_1303_8
    · exact ball11_pre_1303_9
    · exact ball11_pre_1303_10
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1318 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1318).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1368 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1368).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1392 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1392).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1412 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1412).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1452 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1452).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466_0 : (((chunkList 10 62 [4, 5, 1, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466_1 : (((chunkList 10 62 [4, 5, 1, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466_2 : (((chunkList 10 62 [4, 5, 1, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466_3 : (((chunkList 10 62 [4, 5, 1, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466_4 : (((chunkList 10 62 [4, 5, 1, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1466 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1466).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1466).take 1 = [[4, 5, 1, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1466_0
    · exact ball11_pre_1466_1
    · exact ball11_pre_1466_2
    · exact ball11_pre_1466_3
    · exact ball11_pre_1466_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1486 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1486).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1513 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1513).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_0 : (((chunkList 10 62 [5, 0, 1, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_1 : (((chunkList 10 62 [5, 0, 1, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_2 : (((chunkList 10 62 [5, 0, 1, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_3 : (((chunkList 10 62 [5, 0, 1, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_4 : (((chunkList 10 62 [5, 0, 1, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_5 : (((chunkList 10 62 [5, 0, 1, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_6 : (((chunkList 10 62 [5, 0, 1, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_7 : (((chunkList 10 62 [5, 0, 1, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_8 : (((chunkList 10 62 [5, 0, 1, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_9 : (((chunkList 10 62 [5, 0, 1, 3]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_10 : (((chunkList 10 62 [5, 0, 1, 3]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_11 : (((chunkList 10 62 [5, 0, 1, 3]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_12 : (((chunkList 10 62 [5, 0, 1, 3]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_13 : (((chunkList 10 62 [5, 0, 1, 3]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_14 : (((chunkList 10 62 [5, 0, 1, 3]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_15 : (((chunkList 10 62 [5, 0, 1, 3]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_16 : (((chunkList 10 62 [5, 0, 1, 3]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_17 : (((chunkList 10 62 [5, 0, 1, 3]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_18 : (((chunkList 10 62 [5, 0, 1, 3]).drop (18 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_19 : (((chunkList 10 62 [5, 0, 1, 3]).drop (19 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_20 : (((chunkList 10 62 [5, 0, 1, 3]).drop (20 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_21 : (((chunkList 10 62 [5, 0, 1, 3]).drop (21 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537_22 : (((chunkList 10 62 [5, 0, 1, 3]).drop (22 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1537 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1537).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1537).take 1 = [[5, 0, 1, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 23 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1537_0
    · exact ball11_pre_1537_1
    · exact ball11_pre_1537_2
    · exact ball11_pre_1537_3
    · exact ball11_pre_1537_4
    · exact ball11_pre_1537_5
    · exact ball11_pre_1537_6
    · exact ball11_pre_1537_7
    · exact ball11_pre_1537_8
    · exact ball11_pre_1537_9
    · exact ball11_pre_1537_10
    · exact ball11_pre_1537_11
    · exact ball11_pre_1537_12
    · exact ball11_pre_1537_13
    · exact ball11_pre_1537_14
    · exact ball11_pre_1537_15
    · exact ball11_pre_1537_16
    · exact ball11_pre_1537_17
    · exact ball11_pre_1537_18
    · exact ball11_pre_1537_19
    · exact ball11_pre_1537_20
    · exact ball11_pre_1537_21
    · exact ball11_pre_1537_22
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1547 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1547).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_0 : (((chunkList 10 62 [5, 0, 3, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_1 : (((chunkList 10 62 [5, 0, 3, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_2 : (((chunkList 10 62 [5, 0, 3, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_3 : (((chunkList 10 62 [5, 0, 3, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_4 : (((chunkList 10 62 [5, 0, 3, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_5 : (((chunkList 10 62 [5, 0, 3, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_6 : (((chunkList 10 62 [5, 0, 3, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_7 : (((chunkList 10 62 [5, 0, 3, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_8 : (((chunkList 10 62 [5, 0, 3, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_9 : (((chunkList 10 62 [5, 0, 3, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_10 : (((chunkList 10 62 [5, 0, 3, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_11 : (((chunkList 10 62 [5, 0, 3, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_12 : (((chunkList 10 62 [5, 0, 3, 1]).drop (12 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_13 : (((chunkList 10 62 [5, 0, 3, 1]).drop (13 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_14 : (((chunkList 10 62 [5, 0, 3, 1]).drop (14 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_15 : (((chunkList 10 62 [5, 0, 3, 1]).drop (15 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_16 : (((chunkList 10 62 [5, 0, 3, 1]).drop (16 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549_17 : (((chunkList 10 62 [5, 0, 3, 1]).drop (17 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1549 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1549).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1549).take 1 = [[5, 0, 3, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 18 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1549_0
    · exact ball11_pre_1549_1
    · exact ball11_pre_1549_2
    · exact ball11_pre_1549_3
    · exact ball11_pre_1549_4
    · exact ball11_pre_1549_5
    · exact ball11_pre_1549_6
    · exact ball11_pre_1549_7
    · exact ball11_pre_1549_8
    · exact ball11_pre_1549_9
    · exact ball11_pre_1549_10
    · exact ball11_pre_1549_11
    · exact ball11_pre_1549_12
    · exact ball11_pre_1549_13
    · exact ball11_pre_1549_14
    · exact ball11_pre_1549_15
    · exact ball11_pre_1549_16
    · exact ball11_pre_1549_17
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_0 : (((chunkList 10 62 [5, 1, 2, 3]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_1 : (((chunkList 10 62 [5, 1, 2, 3]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_2 : (((chunkList 10 62 [5, 1, 2, 3]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_3 : (((chunkList 10 62 [5, 1, 2, 3]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_4 : (((chunkList 10 62 [5, 1, 2, 3]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_5 : (((chunkList 10 62 [5, 1, 2, 3]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_6 : (((chunkList 10 62 [5, 1, 2, 3]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_7 : (((chunkList 10 62 [5, 1, 2, 3]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579_8 : (((chunkList 10 62 [5, 1, 2, 3]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1579 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1579).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1579).take 1 = [[5, 1, 2, 3]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 9 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1579_0
    · exact ball11_pre_1579_1
    · exact ball11_pre_1579_2
    · exact ball11_pre_1579_3
    · exact ball11_pre_1579_4
    · exact ball11_pre_1579_5
    · exact ball11_pre_1579_6
    · exact ball11_pre_1579_7
    · exact ball11_pre_1579_8
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1595 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1595).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1614_0 : (((chunkList 10 62 [5, 2, 0, 6]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1614_1 : (((chunkList 10 62 [5, 2, 0, 6]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1614 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1614).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1614).take 1 = [[5, 2, 0, 6]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 2 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1614_0
    · exact ball11_pre_1614_1
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619_0 : (((chunkList 10 62 [5, 2, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619_1 : (((chunkList 10 62 [5, 2, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619_2 : (((chunkList 10 62 [5, 2, 1, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619_3 : (((chunkList 10 62 [5, 2, 1, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619_4 : (((chunkList 10 62 [5, 2, 1, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1619 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1619).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1619).take 1 = [[5, 2, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 5 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1619_0
    · exact ball11_pre_1619_1
    · exact ball11_pre_1619_2
    · exact ball11_pre_1619_3
    · exact ball11_pre_1619_4
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1634 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1634).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_0 : (((chunkList 10 62 [5, 3, 0, 1]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_1 : (((chunkList 10 62 [5, 3, 0, 1]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_2 : (((chunkList 10 62 [5, 3, 0, 1]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_3 : (((chunkList 10 62 [5, 3, 0, 1]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_4 : (((chunkList 10 62 [5, 3, 0, 1]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_5 : (((chunkList 10 62 [5, 3, 0, 1]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_6 : (((chunkList 10 62 [5, 3, 0, 1]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_7 : (((chunkList 10 62 [5, 3, 0, 1]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_8 : (((chunkList 10 62 [5, 3, 0, 1]).drop (8 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_9 : (((chunkList 10 62 [5, 3, 0, 1]).drop (9 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_10 : (((chunkList 10 62 [5, 3, 0, 1]).drop (10 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646_11 : (((chunkList 10 62 [5, 3, 0, 1]).drop (11 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1646 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1646).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1646).take 1 = [[5, 3, 0, 1]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 12 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1646_0
    · exact ball11_pre_1646_1
    · exact ball11_pre_1646_2
    · exact ball11_pre_1646_3
    · exact ball11_pre_1646_4
    · exact ball11_pre_1646_5
    · exact ball11_pre_1646_6
    · exact ball11_pre_1646_7
    · exact ball11_pre_1646_8
    · exact ball11_pre_1646_9
    · exact ball11_pre_1646_10
    · exact ball11_pre_1646_11
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1669 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1669).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1702 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1702).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1726 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1726).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_0 : (((chunkList 10 62 [6, 0, 1, 4]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_1 : (((chunkList 10 62 [6, 0, 1, 4]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_2 : (((chunkList 10 62 [6, 0, 1, 4]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_3 : (((chunkList 10 62 [6, 0, 1, 4]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_4 : (((chunkList 10 62 [6, 0, 1, 4]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731_5 : (((chunkList 10 62 [6, 0, 1, 4]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1731 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1731).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1731).take 1 = [[6, 0, 1, 4]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 6 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1731_0
    · exact ball11_pre_1731_1
    · exact ball11_pre_1731_2
    · exact ball11_pre_1731_3
    · exact ball11_pre_1731_4
    · exact ball11_pre_1731_5
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1742 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1742).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_0 : (((chunkList 10 62 [6, 1, 2, 0]).drop (0 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_1 : (((chunkList 10 62 [6, 1, 2, 0]).drop (1 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_2 : (((chunkList 10 62 [6, 1, 2, 0]).drop (2 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_3 : (((chunkList 10 62 [6, 1, 2, 0]).drop (3 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_4 : (((chunkList 10 62 [6, 1, 2, 0]).drop (4 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_5 : (((chunkList 10 62 [6, 1, 2, 0]).drop (5 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_6 : (((chunkList 10 62 [6, 1, 2, 0]).drop (6 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761_7 : (((chunkList 10 62 [6, 1, 2, 0]).drop (7 * 8)).take 8).all
    (ryser11LeCheck 49787897503031) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1761 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1761).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by
  have hpre : ((permsInBallAux 4 0 62 (List.range 10)).drop 1761).take 1 = [[6, 1, 2, 0]] := by
    decide +kernel
  rw [hpre, List.all_cons, List.all_nil, Bool.and_true, ballChunk_eq_all_chunkList]
  exact all_of_chunks _ _ 8 8 (by decide +kernel) (fun j hj => by
    interval_cases j
    · exact ball11_pre_1761_0
    · exact ball11_pre_1761_1
    · exact ball11_pre_1761_2
    · exact ball11_pre_1761_3
    · exact ball11_pre_1761_4
    · exact ball11_pre_1761_5
    · exact ball11_pre_1761_6
    · exact ball11_pre_1761_7
  )

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1776 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1776).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1809 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1809).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1840 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1840).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1864 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1864).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1894 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1894).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1921 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1921).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1922 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1922).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball11_pre_1946 : (((permsInBallAux 4 0 62 (List.range 10)).drop 1946).take 1).all
    (ballChunk 10 62 (ryser11LeCheck 49787897503031)) = true := by decide +kernel

end ToeplitzPerm
