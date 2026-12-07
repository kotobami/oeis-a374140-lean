import ToeplitzPerm

-- 0. Exact Conjecture statement & base cases
#print axioms ToeplitzPerm.oeis_a374140_conjecture_iff_nat
#print axioms ToeplitzPerm.oeis_a374140_at_1
#print axioms ToeplitzPerm.oeis_a374140_at_2
#print axioms ToeplitzPerm.oeis_a374140_at_3
#print axioms ToeplitzPerm.oeis_a374140_at_4

-- 1. Unconditional Theorem A(1) & A(2) (HLP371 + Sinkhorn existence/uniqueness)
#print axioms ToeplitzPerm.hlp371_proved
#print axioms ToeplitzPerm.cap_min_general_unconditional
#print axioms ToeplitzPerm.exists_sinkhorn_scaling
#print axioms ToeplitzPerm.sinkhorn_scaling_unique
#print axioms ToeplitzPerm.sinkhorn_toeplitz_persymm
#print axioms ToeplitzPerm.log_cap_ratio_ge_unconditional
#print axioms ToeplitzPerm.linear_drift_ge_unconditional

-- 2. Gurvits 2008 & Egorychev–Falikman (van der Waerden)
#print axioms ToeplitzPerm.gurvits_perm_ge_cap
#print axioms ToeplitzPerm.egorychev_falikman_proved

-- 3. Unconditional Theorem B(1), B(2), B(3) (Wick + Global Regime Elimination)
#print axioms ToeplitzPerm.wick_amgm_bound
#print axioms ToeplitzPerm.perm_P0_le_exp8
#print axioms ToeplitzPerm.global_regime_elimination_unconditional

-- 4. Small sizes kernel verification (1 <= n <= 8)
#print axioms ToeplitzPerm.oeis_a374140_small_n

-- 5. Asymptotic Theorem C pipeline (Lemma 5.2, 6.1, 6.2, 6.3, 6.4, and flagship n >= 2^66)
#print axioms ToeplitzPerm.lemma_5_2_i
#print axioms ToeplitzPerm.lemma_5_2_ii
#print axioms ToeplitzPerm.lemma_5_2_iii
#print axioms ToeplitzPerm.lemma_5_2_iv
#print axioms ToeplitzPerm.lemma_5_2_v
#print axioms ToeplitzPerm.lemma_5_2_vi
#print axioms ToeplitzPerm.crude_submatrix_bounds
#print axioms ToeplitzPerm.cofactor_contraction_bound
#print axioms ToeplitzPerm.normCofactor_sub_one_le
#print axioms ToeplitzPerm.lemma_6_3
#print axioms ToeplitzPerm.lemma_6_4
#print axioms ToeplitzPerm.oeis_a374140_large_n

-- 6. Obstructions
#print axioms ToeplitzPerm.Obstructions.adjacent_swap_counterexample_distinct_n4
#print axioms ToeplitzPerm.Obstructions.diag_bound_necessary_n5

-- 7. Extension (2026-11-28 v2): in-kernel verification for n = 9, 10 and the combined proven range
#print axioms ToeplitzPerm.ryser9LeCheck_sound
#print axioms ToeplitzPerm.ryser10LeCheck_sound
#print axioms ToeplitzPerm.all_of_chunks
#print axioms ToeplitzPerm.T0Nat_perm_9
#print axioms ToeplitzPerm.T0Nat_perm_10
#print axioms ToeplitzPerm.oeis_a374140_at_9
#print axioms ToeplitzPerm.oeis_a374140_at_10
#print axioms ToeplitzPerm.oeis_a374140_small_n_le_10
#print axioms ToeplitzPerm.oeis_a374140_proven_range
#print axioms ToeplitzPerm.oeis_a374140_conjecture_of_middle
#print axioms ToeplitzPerm.toepOfDiag_sortedDiag

-- 8. Reductions of the full conjecture to rearrangement hypotheses (added 2026-11-30)
#print axioms ToeplitzPerm.oeis_a374140_at_of_polarization
#print axioms ToeplitzPerm.oeis_a374140_conjecture_of_polarization
#print axioms ToeplitzPerm.oeis_a374140_at_of_q1
#print axioms ToeplitzPerm.oeis_a374140_conjecture_of_q1

-- 9. Extension (2026-12-01): in-kernel verification for n = 11 and the updated proven range
#print axioms ToeplitzPerm.ryser11LeCheck_sound
#print axioms ToeplitzPerm.T0Nat_perm_11
#print axioms ToeplitzPerm.oeis_a374140_at_11
#print axioms ToeplitzPerm.oeis_a374140_small_n_le_11
#print axioms ToeplitzPerm.oeis_a374140_proven_range_11
#print axioms ToeplitzPerm.oeis_a374140_conjecture_of_middle_12
