import ToeplitzPerm.SmallCasesUpTo10
import ToeplitzPerm.SmallCases11

/-!
# Proven Range of OEIS A374140 (small sizes `≤ 11` and large sizes `≥ 2^66`)

* `oeis_a374140_small_n_le_11`: all `1 ≤ n ≤ 11`, adding `oeis_a374140_at_11` to
  `oeis_a374140_small_n_le_10`.
* `oeis_a374140_proven_range_11`: the union with Theorem C (`oeis_a374140_large_n`, `n ≥ 2^66`).
* `oeis_a374140_conjecture_of_middle_12`: the full conjecture follows from `12 ≤ n < 2^66`.
-/

namespace ToeplitzPerm

/-- **Small sizes up to 11**: OEIS A374140 holds for all `1 ≤ n ≤ 11` (kernel-verified). -/
theorem oeis_a374140_small_n_le_11 : ∀ n : ℕ, 1 ≤ n → n ≤ 11 → OEIS_A374140_At n := by
  intro n h1 h11
  rcases Nat.lt_or_ge n 11 with h | h
  · exact oeis_a374140_small_n_le_10 n h1 (by omega)
  · have : n = 11 := by omega
    subst this
    exact oeis_a374140_at_11

/-- **Everything proven so far**: `1 ≤ n ≤ 11` or `n ≥ 2^66`. -/
theorem oeis_a374140_proven_range_11 :
    ∀ n : ℕ, 1 ≤ n → (n ≤ 11 ∨ N0_threshold ≤ n) → OEIS_A374140_At n := by
  intro n h1 h
  rcases h with h | h
  · exact oeis_a374140_small_n_le_11 n h1 h
  · exact oeis_a374140_large_n n h

/-- **Exact remaining gap**: the full conjecture follows from the middle range `12 ≤ n < 2^66`. -/
theorem oeis_a374140_conjecture_of_middle_12
    (hmid : ∀ n : ℕ, 12 ≤ n → n < N0_threshold → OEIS_A374140_At n) :
    OEIS_A374140_Conjecture_Nat := by
  intro n h1
  by_cases hs : n ≤ 11
  · exact oeis_a374140_proven_range_11 n h1 (Or.inl hs)
  · by_cases hl : N0_threshold ≤ n
    · exact oeis_a374140_proven_range_11 n h1 (Or.inr hl)
    · exact hmid n (by omega) (by omega)

end ToeplitzPerm
