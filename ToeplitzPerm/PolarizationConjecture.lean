import ToeplitzPerm.Conjecture

/-!
# Formal Statement of the Two-Point Rearrangement (Polarization) Conjecture

**Statement only — nothing here is proved, and nothing else in the project depends on it.**

Place the multiset `{1, 1, 1, 2, 2, …, n-1, n-1}` on the `2n - 1` diagonals `δ = j - i ∈ [-(n-1), n-1]`
of an `n × n` (not necessarily symmetric) Toeplitz matrix. For `q ≠ 0`, the polarization with respect to
the reflection `x ↦ q - x` puts the smaller of `v x`, `v (q - x)` on the diagonal closer to `0`.
`PolarizationConjecture n` says that this never increases the permanent.

It was checked exhaustively for `n ≤ 7` (for `n = 7`: 32,432,400 arrangements and 560,155,740
reflections, exact integer arithmetic) and on random arrangements for `n = 8, 9, 10`; see
`research/polar.cpp`, `research/polar7.c`, `research/polar_rand.c`. It is false for general values.

Why it would suffice: every polarization that changes `v` strictly increases `∑ |x| * v x`, so
repeated polarizations stop after finitely many steps at an arrangement fixed by all of them; such an
arrangement satisfies `|x| < |y| → v x ≤ v y`, which for this multiset is exactly the sorted
symmetric arrangement, i.e. `T0Nat n`. Starting from the symmetric arrangement of a permutation `π`
gives `(T0Nat n).permanent ≤ (toeplitzMatrixNat π).permanent`. (This reduction is not yet
formalized.)
-/

namespace ToeplitzPerm

/-- Non-symmetric `n × n` Toeplitz matrix with value `v δ` on the diagonal `δ = j - i`. -/
def toepOfDiag (n : ℕ) (v : ℤ → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => v ((j : ℤ) - (i : ℤ))

/-- Polarization of `v` with respect to `x ↦ q - x` inside the window `|x| ≤ n - 1`. -/
def polarize (n : ℕ) (q : ℤ) (v : ℤ → ℕ) : ℤ → ℕ := fun x =>
  if |x| ≤ (n : ℤ) - 1 ∧ |q - x| ≤ (n : ℤ) - 1 then
    if |x| < |q - x| then min (v x) (v (q - x))
    else if |q - x| < |x| then max (v x) (v (q - x))
    else v x
  else v x

/-- The window values of `v` form the multiset `{1, 1, 1, 2, 2, …, n-1, n-1}`. -/
def IsAPArrangement (n : ℕ) (v : ℤ → ℕ) : Prop :=
  (Multiset.range (2 * n - 1)).map (fun k : ℕ => v ((k : ℤ) - ((n : ℤ) - 1))) =
    ({1} : Multiset ℕ) + (Multiset.range (n - 1)).map (· + 1) + (Multiset.range (n - 1)).map (· + 1)

/-- **Two-point rearrangement conjecture** at size `n` (open). -/
def PolarizationConjecture (n : ℕ) : Prop :=
  ∀ (v : ℤ → ℕ) (q : ℤ), q ≠ 0 → IsAPArrangement n v →
    (toepOfDiag n (polarize n q v)).permanent ≤ (toepOfDiag n v).permanent

/-- Sanity check: the sorted symmetric arrangement gives `T0Nat`. -/
def sortedDiag : ℤ → ℕ := fun x => if x = 0 then 1 else x.natAbs

lemma toepOfDiag_sortedDiag (n : ℕ) : toepOfDiag n sortedDiag = T0Nat n := by
  ext i j
  rw [T0Nat_apply]
  unfold toepOfDiag sortedDiag natDist
  by_cases h : i = j
  · subst h; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    have hz : ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
    simp only [hz, ↓reduceIte, h]
    omega

end ToeplitzPerm
