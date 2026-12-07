import ToeplitzPerm.SmallCases9
import ToeplitzPerm.SmallCases10
import ToeplitzPerm.AsymptoticTheoremC

/-!
# Proven Range of OEIS A374140 (small sizes `≤ 10` and large sizes `≥ 2^66`)

* `oeis_a374140_small_n_le_10`: all `1 ≤ n ≤ 10`, combining `oeis_a374140_small_n` (`n ≤ 8`)
  with the new in-kernel proofs `oeis_a374140_at_9` and `oeis_a374140_at_10`.
* `oeis_a374140_proven_range`: the union with Theorem C (`oeis_a374140_large_n`, `n ≥ 2^66`).

The full conjecture `OEIS_A374140_Conjecture_Nat` is equivalent to closing the remaining range
`11 ≤ n < 2^66` (see `oeis_a374140_conjecture_of_middle`).
-/

namespace ToeplitzPerm

/-- **Small sizes up to 10**: OEIS A374140 holds for all `1 ≤ n ≤ 10` (kernel-verified). -/
theorem oeis_a374140_small_n_le_10 : ∀ n : ℕ, 1 ≤ n → n ≤ 10 → OEIS_A374140_At n := by
  intro n h1 h10
  rcases Nat.lt_or_ge n 9 with h | h
  · exact oeis_a374140_small_n n h1 (by omega)
  · interval_cases n
    · exact oeis_a374140_at_9
    · exact oeis_a374140_at_10

/-- **Everything proven so far**: `1 ≤ n ≤ 10` or `n ≥ 2^66`. -/
theorem oeis_a374140_proven_range :
    ∀ n : ℕ, 1 ≤ n → (n ≤ 10 ∨ N0_threshold ≤ n) → OEIS_A374140_At n := by
  intro n h1 h
  rcases h with h | h
  · exact oeis_a374140_small_n_le_10 n h1 h
  · exact oeis_a374140_large_n n h

/-- **Exact remaining gap**: the full conjecture follows from the middle range `11 ≤ n < 2^66`. -/
theorem oeis_a374140_conjecture_of_middle
    (hmid : ∀ n : ℕ, 11 ≤ n → n < N0_threshold → OEIS_A374140_At n) :
    OEIS_A374140_Conjecture_Nat := by
  intro n h1
  by_cases hs : n ≤ 10
  · exact oeis_a374140_proven_range n h1 (Or.inl hs)
  · by_cases hl : N0_threshold ≤ n
    · exact oeis_a374140_proven_range n h1 (Or.inr hl)
    · exact hmid n (by omega) (by omega)

end ToeplitzPerm
