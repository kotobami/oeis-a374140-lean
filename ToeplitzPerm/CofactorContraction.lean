import ToeplitzPerm.SinkhornPerturbation

/-!
# Uniform Submatrix Bounds and Dobrushin–Birkhoff Cofactor Contraction (Lemmas 6.1 & 6.2)

For any positive symmetric doubly stochastic `n × n` matrix `P` satisfying `IsRegularDS P`
(i.e. `(H1)–(H3)` with `B = 64`, `θ = 63/64`, density `≥ 7n/10` for entries `≥ 1/(64n)`):

* **Submatrix representation**: `submat P r c := P.submatrix r c` for injective index maps
  `r c : Fin k → Fin n`, so deleting `(a, b)` is definitionally
  `delRowCol (submat P r c) a b = submat P (r ∘ a.succAbove) (c ∘ b.succAbove)`.
* **Lemma 6.1 (`crude_submatrix_bounds`)**: for any `(k + 1) × (k + 1)` submatrix `Q = submat P r c`
  with `s = n - (k + 1)` satisfying `10 * s ≤ n` and `100 ≤ n`:
  `(2 ^ 33 : ℝ)⁻¹ ≤ normCofactor Q a b ≤ 2 ^ 20`.
  Proved via two explicit combinatorial switching injections (`switchUp` and `switchDown`) and
  pigeonhole on `(H3)`.
* **Lemma 6.2 (`cofactor_contraction_bound`, `normCofactor_sub_one_le`)**: with
  `T' := 128 * (4 * Nat.log 2 n + 60)` and `T3 := 2 * T'`, for all `N0_threshold ≤ n` and all
  `0 ≤ s ≤ T' + 1`, every `(n - s) × (n - s)` submatrix `Q = submat P r c` satisfies:
  `normCofactor Q a b₁ / normCofactor Q a b₂ - 1 ≤ 2 ^ 22 * (s + 1) / n`,
  `normCofactor Q a₁ b / normCofactor Q a₂ b - 1 ≤ 2 ^ 22 * (s + 1) / n`,
  and at `s = 0`: `|normCofactor P i j - 1| ≤ 2 ^ 22 / n`.
-/

open Finset BigOperators Matrix Equiv

namespace ToeplitzPerm

/-! ### 1. Submatrices via Injective Index Maps and Positivity of Permanents -/

/-- Submatrix of `P` indexed by row map `r` and column map `c`. -/
def submat {n k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r c : Fin k → Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  P.submatrix r c

lemma delRowCol_submat {n k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin (k + 1) → Fin n) (a b : Fin (k + 1)) :
    delRowCol (submat P r c) a b = submat P (r ∘ a.succAbove) (c ∘ b.succAbove) := rfl

lemma submat_transpose_of_symm {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : ∀ i j, P i j = P j i) (r c : Fin k → Fin n) :
    (submat P r c)ᵀ = submat P c r := by
  ext a b; exact hsymm (r b) (c a)

lemma normCofactor_transpose {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (a b : Fin (k + 1)) :
    normCofactor Qᵀ b a = normCofactor Q a b := by
  unfold normCofactor
  have hdel : delRowCol Qᵀ b a = (delRowCol Q a b)ᵀ := rfl
  rw [hdel, Matrix.permanent_transpose, Matrix.permanent_transpose]

/-- Any matrix with strictly positive real entries has strictly positive permanent. -/
lemma permanent_pos_of_pos {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : ∀ i j, 0 < Q i j) : 0 < Q.permanent := by
  unfold Matrix.permanent
  exact Finset.sum_pos (fun σ _ => Finset.prod_pos (fun i _ => hQ (σ i) i)) Finset.univ_nonempty

lemma normCofactor_pos_of_pos {k : ℕ} {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hQ : ∀ i j, 0 < Q i j) (a b : Fin (k + 1)) : 0 < normCofactor Q a b :=
  div_pos (permanent_pos_of_pos (fun x y => hQ _ _)) (permanent_pos_of_pos hQ)

/-! ### 2. Lemma 6.1: Uniform Crude Submatrix Cofactor Bounds -/

/-- Helper: counting how many indices in `Fin m` map via an injection `f : Fin m → Fin n` into a
subset `S ⊆ Finset.univ` of size at least `c`: at least `c - (n - m)` indices hit `S`. -/
private lemma card_preimage_ge {n m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (S : Finset (Fin n)) :
    S.card + m ≤ n + (Finset.univ.filter (fun x : Fin m => f x ∈ S)).card := by
  let img := Finset.univ.image f
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hinter_eq : (Finset.univ.filter (fun x : Fin m => f x ∈ S)).card = (S ∩ img).card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
    · intro x₁ _ x₂ _ heq
      exact hf heq
    · intro y hy
      have hmem := Finset.mem_inter.mp hy
      rcases Finset.mem_image.mp hmem.2 with ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem.1⟩, rfl⟩
  have hunion : (S ∪ img).card ≤ n := by
    calc (S ∪ img).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hinc := Finset.card_union_add_card_inter S img
  omega

/-- Two-switch injection `switchUp a b : Perm (Fin k) × Fin k → Perm (Fin (k + 1))`:
given `σ ∈ Perm (Fin k)` and `x ∈ Fin k`, maps `b ↦ a.succAbove (σ x)`, `b.succAbove x ↦ a`,
and `b.succAbove z ↦ a.succAbove (σ z)` for `z ≠ x`. -/
private noncomputable def switchUp {k : ℕ} (a b : Fin (k + 1))
    (σ : Perm (Fin k)) (x : Fin k) : Perm (Fin (k + 1)) :=
  let τ0 : Perm (Fin (k + 1)) := ((permFixingEquiv a b).symm σ).1
  τ0 * Equiv.swap b (b.succAbove x)

private lemma switchUp_apply_b {k : ℕ} (a b : Fin (k + 1)) (σ : Perm (Fin k)) (x : Fin k) :
    switchUp a b σ x b = a.succAbove (σ x) := by
  dsimp [switchUp, permFixingEquiv]
  simp [Equiv.swap_apply_left, Fin.succAbove_ne]

private lemma switchUp_apply_x {k : ℕ} (a b : Fin (k + 1)) (σ : Perm (Fin k)) (x : Fin k) :
    switchUp a b σ x (b.succAbove x) = a := by
  dsimp [switchUp, permFixingEquiv]
  simp [Equiv.swap_apply_right]

private lemma switchUp_apply_other {k : ℕ} (a b : Fin (k + 1)) (σ : Perm (Fin k)) (x z : Fin k)
    (hz : z ≠ x) :
    switchUp a b σ x (b.succAbove z) = a.succAbove (σ z) := by
  dsimp [switchUp]
  have h1 : b.succAbove z ≠ b := Fin.succAbove_ne b z
  have h2 : b.succAbove z ≠ b.succAbove x := fun h => hz (Fin.succAbove_right_injective h)
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  dsimp [permFixingEquiv]
  simp [h1]

private lemma switchUp_injective {k : ℕ} (a b : Fin (k + 1)) :
    Function.Injective (fun p : Perm (Fin k) × Fin k => switchUp a b p.1 p.2) := by
  intro ⟨σ₁, x₁⟩ ⟨σ₂, x₂⟩ heq
  dsimp only at heq
  have hx : x₁ = x₂ := by
    have h1 := switchUp_apply_x a b σ₁ x₁
    rw [heq] at h1
    by_contra hne
    have h2 := switchUp_apply_other a b σ₂ x₂ x₁ hne
    rw [h1] at h2
    exact Fin.succAbove_ne a (σ₂ x₁) h2.symm
  subst hx
  have hσ : σ₁ = σ₂ := Equiv.ext fun z => by
    by_cases hz : z = x₁
    · subst hz
      have h1 := switchUp_apply_b a b σ₁ z
      have h2 := switchUp_apply_b a b σ₂ z
      rw [heq] at h1
      exact Fin.succAbove_right_injective (h1.symm.trans h2)
    · have h1 := switchUp_apply_other a b σ₁ x₁ z hz
      have h2 := switchUp_apply_other a b σ₂ x₁ z hz
      rw [heq] at h1
      exact Fin.succAbove_right_injective (h1.symm.trans h2)
  exact Prod.ext hσ rfl

private lemma switchUp_prod {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (a b : Fin (k + 1)) (σ : Perm (Fin k)) (x : Fin k)
    (hQ : ∀ i j, 0 < Q i j) :
    (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) * Q (a.succAbove (σ x)) (b.succAbove x) =
      (∏ z : Fin k, delRowCol Q a b (σ z) z) * (Q a (b.succAbove x) * Q (a.succAbove (σ x)) b) := by
  rw [Fin.prod_univ_succAbove _ b, switchUp_apply_b]
  have hprod : ∏ z : Fin k, Q (switchUp a b σ x (b.succAbove z)) (b.succAbove z) =
      Q a (b.succAbove x) * ∏ z ∈ Finset.univ.erase x, delRowCol Q a b (σ z) z := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), switchUp_apply_x]
    congr 1
    apply Finset.prod_congr rfl; intro z hz
    rw [switchUp_apply_other a b σ x z (Finset.ne_of_mem_erase hz)]
    rfl
  rw [hprod]
  have hrhs : ∏ z : Fin k, delRowCol Q a b (σ z) z =
      Q (a.succAbove (σ x)) (b.succAbove x) * ∏ z ∈ Finset.univ.erase x, delRowCol Q a b (σ z) z := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]; rfl
  rw [hrhs]; ring

/-- Three-switch map for the lower bound: given `τ ∈ Perm (Fin (k + 1))` with `τ b ≠ a`
and an auxiliary column `x₂ ∈ Fin k` with `b.succAbove x₂ ≠ τ.symm a`, produces
`(σ, x₁, x₂) : Perm (Fin k) × Fin k × Fin k` where `x₁ = succAboveInv b (τ.symm a)` and
`σ` swaps the images of `x₁` and `x₂` after deleting `(a, b)`. -/
private noncomputable def switchDownPerm {k : ℕ} (a b : Fin (k + 1))
    (τ : Perm (Fin (k + 1))) (hτ : τ b ≠ a) (x₂ : Fin k)
    (hx₂ : b.succAbove x₂ ≠ τ.symm a) : Perm (Fin k) :=
  let x₁ : Fin k := succAboveInv b (τ.symm a) (fun h => hτ (by rw [← h, apply_symm_apply]))
  let τ' : Perm (Fin (k + 1)) := τ * Equiv.swap b (b.succAbove x₁)
  have hτ' : τ' b = a := by
    dsimp [τ', x₁]; rw [Equiv.swap_apply_left, succAbove_succAboveInv, apply_symm_apply]
  permFixingEquiv a b ⟨τ', hτ'⟩ * Equiv.swap x₁ x₂

private lemma switchDown_apply_x1 {k : ℕ} (a b : Fin (k + 1))
    (τ : Perm (Fin (k + 1))) (hτ : τ b ≠ a) (x₂ : Fin k)
    (hx₂ : b.succAbove x₂ ≠ τ.symm a) :
    let x₁ : Fin k := succAboveInv b (τ.symm a) (fun h => hτ (by rw [← h, apply_symm_apply]))
    a.succAbove (switchDownPerm a b τ hτ x₂ hx₂ x₁) = τ (b.succAbove x₂) := by
  intro x₁
  dsimp [switchDownPerm]
  rw [Equiv.swap_apply_left]
  simp only [permFixingEquiv, Equiv.coe_fn_mk, succAbove_succAboveInv, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne b x₂) hx₂]

private lemma switchDown_apply_x2 {k : ℕ} (a b : Fin (k + 1))
    (τ : Perm (Fin (k + 1))) (hτ : τ b ≠ a) (x₂ : Fin k)
    (hx₂ : b.succAbove x₂ ≠ τ.symm a) :
    a.succAbove (switchDownPerm a b τ hτ x₂ hx₂ x₂) = τ b := by
  dsimp [switchDownPerm]
  rw [Equiv.swap_apply_right]
  simp only [permFixingEquiv, Equiv.coe_fn_mk, succAbove_succAboveInv,
    Equiv.Perm.mul_apply, Equiv.swap_apply_right]

private lemma switchDown_apply_other {k : ℕ} (a b : Fin (k + 1))
    (τ : Perm (Fin (k + 1))) (hτ : τ b ≠ a) (x₂ z : Fin k)
    (hx₂ : b.succAbove x₂ ≠ τ.symm a)
    (hz1 : b.succAbove z ≠ τ.symm a) (hz2 : z ≠ x₂) :
    a.succAbove (switchDownPerm a b τ hτ x₂ hx₂ z) = τ (b.succAbove z) := by
  let x₁ : Fin k := succAboveInv b (τ.symm a) (fun h => hτ (by rw [← h, apply_symm_apply]))
  have hzx1 : z ≠ x₁ := by
    intro heq; subst heq; exact hz1 (succAbove_succAboveInv _ _ _)
  dsimp [switchDownPerm]
  rw [Equiv.swap_apply_of_ne_of_ne hzx1 hz2]
  simp only [permFixingEquiv, Equiv.coe_fn_mk, succAbove_succAboveInv, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne b z) hz1]

private lemma switchDown_prod {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (a b : Fin (k + 1)) (τ : Perm (Fin (k + 1))) (hτ : τ b ≠ a) (x₂ : Fin k)
    (hx₂ : b.succAbove x₂ ≠ τ.symm a) :
    let x₁ : Fin k := succAboveInv b (τ.symm a) (fun h => hτ (by rw [← h, apply_symm_apply]))
    let σ := switchDownPerm a b τ hτ x₂ hx₂
    (∏ j : Fin (k + 1), Q (τ j) j) *
      (Q (τ (b.succAbove x₂)) (b.succAbove x₁) * Q (τ b) (b.succAbove x₂)) =
    (∏ z : Fin k, delRowCol Q a b (σ z) z) *
      (Q a (b.succAbove x₁) * Q (τ b) b * Q (τ (b.succAbove x₂)) (b.succAbove x₂)) := by
  intro x₁ σ
  have hx1_eq : b.succAbove x₁ = τ.symm a := succAbove_succAboveInv _ _ _
  have hx1_ne_x2 : x₁ ≠ x₂ := fun h => hx₂ (by rw [← h, hx1_eq])
  have hτ_x1 : τ (b.succAbove x₁) = a := by rw [hx1_eq, apply_symm_apply]
  -- Expand LHS product by extracting b, b.succAbove x₁, b.succAbove x₂
  have hL : ∏ j : Fin (k + 1), Q (τ j) j =
      Q (τ b) b * (Q a (b.succAbove x₁) * (Q (τ (b.succAbove x₂)) (b.succAbove x₂) *
        ∏ z ∈ (Finset.univ.erase x₁).erase x₂, Q (τ (b.succAbove z)) (b.succAbove z))) := by
    rw [Fin.prod_univ_succAbove _ b]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₁), hτ_x1]
    congr 1
    have hx2_mem : x₂ ∈ Finset.univ.erase x₁ := Finset.mem_erase.mpr ⟨hx1_ne_x2.symm, Finset.mem_univ x₂⟩
    rw [← Finset.mul_prod_erase _ _ hx2_mem]
  -- Expand RHS product by extracting x₁, x₂
  have hR : ∏ z : Fin k, delRowCol Q a b (σ z) z =
      Q (τ (b.succAbove x₂)) (b.succAbove x₁) * (Q (τ b) (b.succAbove x₂) *
        ∏ z ∈ (Finset.univ.erase x₁).erase x₂, Q (τ (b.succAbove z)) (b.succAbove z)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₁)]
    have hx2_mem : x₂ ∈ Finset.univ.erase x₁ := Finset.mem_erase.mpr ⟨hx1_ne_x2.symm, Finset.mem_univ x₂⟩
    rw [← Finset.mul_prod_erase _ _ hx2_mem]
    have h1 : delRowCol Q a b (σ x₁) x₁ = Q (τ (b.succAbove x₂)) (b.succAbove x₁) := by
      dsimp [delRowCol, Matrix.submatrix, σ]; rw [switchDown_apply_x1]
    have h2 : delRowCol Q a b (σ x₂) x₂ = Q (τ b) (b.succAbove x₂) := by
      dsimp [delRowCol, Matrix.submatrix, σ]; rw [switchDown_apply_x2]
    rw [h1, h2]
    congr 2
    apply Finset.prod_congr rfl; intro z hz
    have hz2 : z ≠ x₂ := (Finset.mem_erase.mp hz).1
    have hz1' : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hz1 : b.succAbove z ≠ τ.symm a := fun h => hz1' (Fin.succAbove_right_injective (h.trans hx1_eq.symm))
    dsimp [delRowCol, Matrix.submatrix, σ]
    rw [switchDown_apply_other a b τ hτ x₂ z hx₂ hz1 hz2]
  rw [hL, hR]; ring

/-- **Lemma 6.1 (Uniform Crude Submatrix Bounds)**:
For any `P` satisfying `IsRegularDS P` with `100 ≤ n` and any `(k + 1) × (k + 1)` submatrix
`Q = submat P r c` (`r, c` injective, `s = n - (k + 1)`, `10 * s ≤ n`):
`(2 ^ 33 : ℝ)⁻¹ ≤ normCofactor Q a b ≤ 2 ^ 20`. -/
theorem crude_submatrix_bounds {n k : ℕ} (hn : 100 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRegularDS P) (hk : k + 1 ≤ n) (hs : 10 * (n - (k + 1)) ≤ n)
    (r c : Fin (k + 1) → Fin n) (hr : Function.Injective r) (hc : Function.Injective c)
    (a b : Fin (k + 1)) :
    (2 ^ 33 : ℝ)⁻¹ ≤ normCofactor (submat P r c) a b ∧
    normCofactor (submat P r c) a b ≤ 2 ^ 20 := by
  rcases hP with ⟨hP_pos, hP_symm, hP_row, hP_col, hH1, hH2, hH3⟩
  let Q := submat P r c
  have hQ_pos : ∀ x y, 0 < Q x y := fun x y => hP_pos (r x) (c y)
  have hQ_perm_pos : 0 < Q.permanent := permanent_pos_of_pos hQ_pos
  have hQab_perm_pos : 0 < (delRowCol Q a b).permanent :=
    permanent_pos_of_pos (fun x y => hQ_pos _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s : ℕ := n - (k + 1)
  have hk_eq : k + s + 1 = n := by omega
  -- Part 1: Upper bound normCofactor Q a b ≤ 2^20 via 2-switch injection `switchUp`
  have hub : normCofactor Q a b ≤ 2 ^ 20 := by
    let Sa : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 / (64 * (n : ℝ)) ≤ P (r a) j)
    let Sb : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 / (64 * (n : ℝ)) ≤ P i (c b))
    have hSa : 7 * n ≤ 10 * Sa.card := hH3 (r a)
    have hSb : 7 * n ≤ 10 * Sb.card := by
      have h := hH3 (c b)
      have heq : Sb = Finset.univ.filter (fun i : Fin n => 1 / (64 * (n : ℝ)) ≤ P (c b) i) := by
        ext i; simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and, hP_symm i (c b)]
      rw [heq]; exact h
    -- For each σ ∈ Perm (Fin k), count good x ∈ Fin k with both Q a (b.succAbove x) and Q (a.succAbove (σ x)) b ≥ 1/(64n)
    let goodX : Perm (Fin k) → Finset (Fin k) := fun σ =>
      Finset.univ.filter (fun x : Fin k =>
        1 / (64 * (n : ℝ)) ≤ Q a (b.succAbove x) ∧ 1 / (64 * (n : ℝ)) ≤ Q (a.succAbove (σ x)) b)
    have hgoodX_card : ∀ σ : Perm (Fin k), n ≤ 4 * (goodX σ).card := by
      intro σ
      let A := Finset.univ.filter (fun x : Fin k => c (b.succAbove x) ∈ Sa)
      let B := Finset.univ.filter (fun x : Fin k => r (a.succAbove (σ x)) ∈ Sb)
      have hA_ge : Sa.card + k ≤ n + A.card :=
        card_preimage_ge (c ∘ b.succAbove) (hc.comp (Fin.succAbove_right_injective)) Sa
      have hB_ge : Sb.card + k ≤ n + B.card :=
        card_preimage_ge (fun x => r (a.succAbove (σ x)))
          (hr.comp ((Fin.succAbove_right_injective).comp σ.injective)) Sb
      have hinter_eq : A ∩ B = goodX σ := by
        ext x; simp [A, B, Sa, Sb, goodX, Q, submat]
      have hunion_le : (A ∪ B).card ≤ k := by
        calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = k := by simp
      have hinc := Finset.card_union_add_card_inter A B
      rw [hinter_eq] at hinc
      omega
    -- Every good (σ, x) gives wt(switchUp a b σ x) ≥ (1 / (2^18 * n)) * wt(σ)
    have hwt_ge : ∀ σ : Perm (Fin k), ∀ x ∈ goodX σ,
        (1 / (2 ^ 18 * (n : ℝ))) * (∏ z : Fin k, delRowCol Q a b (σ z) z) ≤
          ∏ j : Fin (k + 1), Q (switchUp a b σ x j) j := by
      intro σ x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hprod := switchUp_prod Q a b σ x hQ_pos
      have hmid_pos : 0 < Q (a.succAbove (σ x)) (b.succAbove x) := hQ_pos _ _
      have hmid_le : Q (a.succAbove (σ x)) (b.succAbove x) ≤ 64 / (n : ℝ) := hH1 _ _
      have hnum_ge : 1 / (4096 * (n : ℝ) ^ 2) ≤ Q a (b.succAbove x) * Q (a.succAbove (σ x)) b := by
        calc 1 / (4096 * (n : ℝ) ^ 2) = (1 / (64 * (n : ℝ))) * (1 / (64 * (n : ℝ))) := by
              field_simp [ne_of_gt hn_pos]; ring
          _ ≤ Q a (b.succAbove x) * Q (a.succAbove (σ x)) b :=
              mul_le_mul hx'.1 hx'.2 (by positivity) (le_of_lt (hQ_pos _ _))
      have hwt_pos : 0 < ∏ z : Fin k, delRowCol Q a b (σ z) z :=
        Finset.prod_pos (fun z _ => hQ_pos _ _)
      have h1 : (1 / (4096 * (n : ℝ) ^ 2)) * (∏ z : Fin k, delRowCol Q a b (σ z) z) ≤
          (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) * (64 / (n : ℝ)) := by
        calc (1 / (4096 * (n : ℝ) ^ 2)) * (∏ z : Fin k, delRowCol Q a b (σ z) z)
            ≤ (∏ z : Fin k, delRowCol Q a b (σ z) z) * (Q a (b.succAbove x) * Q (a.succAbove (σ x)) b) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnum_ge (le_of_lt hwt_pos)
          _ = (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) * Q (a.succAbove (σ x)) (b.succAbove x) :=
              hprod.symm
          _ ≤ (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) * (64 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmid_le (le_of_lt (Finset.prod_pos (fun j _ => hQ_pos _ _)))
      have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (n : ℝ) / 64 by positivity)
      have hlhs : (1 / (4096 * (n : ℝ) ^ 2)) * (∏ z : Fin k, delRowCol Q a b (σ z) z) * ((n : ℝ) / 64) =
          (1 / (2 ^ 18 * (n : ℝ))) * (∏ z : Fin k, delRowCol Q a b (σ z) z) := by
        field_simp [ne_of_gt hn_pos]; ring
      have hrhs : (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) * (64 / (n : ℝ)) * ((n : ℝ) / 64) =
          ∏ j : Fin (k + 1), Q (switchUp a b σ x j) j := by
        field_simp [ne_of_gt hn_pos]
      linarith
    -- Sum over all σ and good x, using injectivity of `switchUp a b`
    let Sgood : Finset (Perm (Fin k) × Fin k) :=
      Finset.univ.filter (fun p => p.2 ∈ goodX p.1)
    have hsum_le_perm : ∑ p ∈ Sgood, (∏ j : Fin (k + 1), Q (switchUp a b p.1 p.2 j) j) ≤ Q.permanent := by
      have hinj : Set.InjOn (fun p : Perm (Fin k) × Fin k => switchUp a b p.1 p.2) Sgood :=
        fun p₁ _ p₂ _ h => switchUp_injective a b h
      rw [← Finset.sum_image (f := fun τ : Perm (Fin (k + 1)) => ∏ j : Fin (k + 1), Q (τ j) j) hinj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun τ => le_of_lt (Finset.prod_pos (fun j _ => hQ_pos _ _)))
    have hsum_ge : (1 / 2 ^ 20 : ℝ) * (delRowCol Q a b).permanent ≤
        ∑ p ∈ Sgood, (∏ j : Fin (k + 1), Q (switchUp a b p.1 p.2 j) j) := by
      have hsplit : ∑ p ∈ Sgood, (∏ j : Fin (k + 1), Q (switchUp a b p.1 p.2 j) j) =
          ∑ σ : Perm (Fin k), ∑ x ∈ goodX σ, (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro σ _
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          rw [h1.2] at h2; exact h2.2
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) heq
        · intro x hx
          exact ⟨(σ, x), by simp [Sgood, hx], rfl⟩
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          rw [← h1]
      rw [hsplit]
      unfold Matrix.permanent
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro σ _
      have hcardR : (n : ℝ) / 4 ≤ ((goodX σ).card : ℝ) := by
        have hR : (n : ℝ) ≤ 4 * ((goodX σ).card : ℝ) := by exact_mod_cast hgoodX_card σ
        linarith
      have hwt_pos : 0 ≤ ∏ z : Fin k, delRowCol Q a b (σ z) z :=
        le_of_lt (Finset.prod_pos (fun z _ => hQ_pos _ _))
      calc (1 / 2 ^ 20 : ℝ) * (∏ z : Fin k, delRowCol Q a b (σ z) z)
          = ((n : ℝ) / 4) * ((1 / (2 ^ 18 * (n : ℝ))) * (∏ z : Fin k, delRowCol Q a b (σ z) z)) := by
            field_simp [ne_of_gt hn_pos]; ring
        _ ≤ ((goodX σ).card : ℝ) * ((1 / (2 ^ 18 * (n : ℝ))) * (∏ z : Fin k, delRowCol Q a b (σ z) z)) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = ∑ _x ∈ goodX σ, ((1 / (2 ^ 18 * (n : ℝ))) * (∏ z : Fin k, delRowCol Q a b (σ z) z)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ goodX σ, (∏ j : Fin (k + 1), Q (switchUp a b σ x j) j) :=
            Finset.sum_le_sum (fun x hx => hwt_ge σ x hx)
    unfold normCofactor
    rw [div_le_iff₀ hQ_perm_pos]
    linarith
  -- Part 2: Lower bound (2^33)⁻¹ ≤ normCofactor Q a b via 3-switch `switchDownPerm`
  have hlb : (2 ^ 33 : ℝ)⁻¹ ≤ normCofactor Q a b := by
    -- Split perm(Q) into {τ | τ b = a} and {τ | τ b ≠ a}
    have hsplit_perm : Q.permanent =
        Q a b * (delRowCol Q a b).permanent +
        ∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin (k + 1)) => τ b ≠ a),
          ∏ j : Fin (k + 1), Q (τ j) j := by
      have hlap := permanent_laplace_col Q b
      -- Actually split Finset.univ directly into τ b = a and τ b ≠ a
      have h1 : Q.permanent =
          (∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin (k + 1)) => τ b = a), ∏ j, Q (τ j) j) +
          (∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin (k + 1)) => τ b ≠ a), ∏ j, Q (τ j) j) := by
        unfold Matrix.permanent
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Perm (Fin (k + 1)) => τ b = a)]
      rw [h1]
      congr 1
      rw [Matrix.permanent, Finset.mul_sum]
      refine Finset.sum_bij (fun τ hτ => permFixingEquiv a b ⟨τ, (Finset.mem_filter.mp hτ).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro τ₁ hτ₁ τ₂ hτ₂ heq
        exact congrArg Subtype.val ((permFixingEquiv a b).injective heq)
      · intro σ _
        refine ⟨((permFixingEquiv a b).symm σ).1, ?_, (permFixingEquiv a b).apply_symm_apply σ⟩
        simp [((permFixingEquiv a b).symm σ).2]
      · intro τ hτ
        have hτb : τ b = a := (Finset.mem_filter.mp hτ).2
        rw [Fin.prod_univ_succAbove _ b]
        congr 1
        · rw [hτb]
        · apply Finset.prod_congr rfl; intro z _
          unfold delRowCol Matrix.submatrix
          dsimp [permFixingEquiv]
          rw [succAbove_succAboveInv]
    let Tne := Finset.univ.filter (fun τ : Perm (Fin (k + 1)) => τ b ≠ a)
    -- For each τ ∈ Tne, define good x₂ ∈ Fin k with b.succAbove x₂ ≠ τ.symm a,
    -- Q (τ b) (b.succAbove x₂) ≥ 1/(64n), and Q (τ (b.succAbove x₂)) (τ.symm a) ≥ 1/(64n)
    let good2 : Perm (Fin (k + 1)) → Finset (Fin k) := fun τ =>
      Finset.univ.filter (fun x₂ : Fin k =>
        b.succAbove x₂ ≠ τ.symm a ∧
        1 / (64 * (n : ℝ)) ≤ Q (τ b) (b.succAbove x₂) ∧
        1 / (64 * (n : ℝ)) ≤ Q (τ (b.succAbove x₂)) (τ.symm a))
    have hgood2_card : ∀ τ ∈ Tne, n ≤ 4 * (good2 τ).card := by
      intro τ hτ
      have hτne : τ b ≠ a := (Finset.mem_filter.mp hτ).2
      let x₁ : Fin k := succAboveInv b (τ.symm a) (fun h => hτne (by rw [← h, apply_symm_apply]))
      let S1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 / (64 * (n : ℝ)) ≤ P (r (τ b)) j)
      let S2 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 / (64 * (n : ℝ)) ≤ P i (c (τ.symm a)))
      have hS1 : 7 * n ≤ 10 * S1.card := hH3 (r (τ b))
      have hS2 : 7 * n ≤ 10 * S2.card := by
        have h := hH3 (c (τ.symm a))
        have heq : S2 = Finset.univ.filter (fun i : Fin n => 1 / (64 * (n : ℝ)) ≤ P (c (τ.symm a)) i) := by
          ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, hP_symm i (c (τ.symm a))]
        rw [heq]; exact h
      let A := Finset.univ.filter (fun x : Fin k => c (b.succAbove x) ∈ S1)
      let B := Finset.univ.filter (fun x : Fin k => r (τ (b.succAbove x)) ∈ S2)
      have hA_ge : S1.card + k ≤ n + A.card :=
        card_preimage_ge (c ∘ b.succAbove) (hc.comp Fin.succAbove_right_injective) S1
      have hB_ge : S2.card + k ≤ n + B.card :=
        card_preimage_ge (fun x => r (τ (b.succAbove x)))
          (hr.comp (τ.injective.comp Fin.succAbove_right_injective)) S2
      have hsub : (A ∩ B).erase x₁ ⊆ good2 τ := by
        intro x hx
        have hne_x1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
        have hAB := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
        have hA' := (Finset.mem_filter.mp hAB.1).2
        have hB' := (Finset.mem_filter.mp hAB.2).2
        have hne_symm : b.succAbove x ≠ τ.symm a := fun h =>
          hne_x1 (Fin.succAbove_right_injective (h.trans (succAbove_succAboveInv _ _ _).symm))
        simp only [good2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hne_symm, (Finset.mem_filter.mp hA').2, (Finset.mem_filter.mp hB').2⟩
      have hcard_er : (A ∩ B).card - 1 ≤ (good2 τ).card := by
        calc (A ∩ B).card - 1 ≤ ((A ∩ B).erase x₁).card := Finset.pred_card_le_card_erase
          _ ≤ (good2 τ).card := Finset.card_le_card hsub
      have hunion_le : (A ∪ B).card ≤ k := by
        calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = k := by simp
      have hinc := Finset.card_union_add_card_inter A B
      omega
    -- Define the finite set of pairs (τ, x₂) with τ ∈ Tne and x₂ ∈ good2 τ, and inject it into Perm (Fin k) × Fin k × Fin k
    let Pgood : Finset (Perm (Fin (k + 1)) × Fin k) :=
      Finset.univ.filter (fun p => p.1 ∈ Tne ∧ p.2 ∈ good2 p.1)
    let mapDown : Perm (Fin (k + 1)) × Fin k → Perm (Fin k) × Fin k × Fin k := fun p =>
      if h : p.1 b ≠ a ∧ b.succAbove p.2 ≠ p.1.symm a then
        let x₁ : Fin k := succAboveInv b (p.1.symm a) (fun he => h.1 (by rw [← he, apply_symm_apply]))
        (switchDownPerm a b p.1 h.1 p.2 h.2, x₁, p.2)
      else (1, p.2, p.2)
    have hmap_inj : Set.InjOn mapDown Pgood := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hτ₁ : p₁.1 b ≠ a := (Finset.mem_filter.mp h1.1).2
      have hτ₂ : p₂.1 b ≠ a := (Finset.mem_filter.mp h2.1).2
      have hx₁ : b.succAbove p₁.2 ≠ p₁.1.symm a := (Finset.mem_filter.mp h1.2).2.1
      have hx₂ : b.succAbove p₂.2 ≠ p₂.1.symm a := (Finset.mem_filter.mp h2.2).2.1
      dsimp only [mapDown] at heq
      rw [dif_pos ⟨hτ₁, hx₁⟩, dif_pos ⟨hτ₂, hx₂⟩] at heq
      have hσ_eq : switchDownPerm a b p₁.1 hτ₁ p₁.2 hx₁ = switchDownPerm a b p₂.1 hτ₂ p₂.2 hx₂ :=
        congrArg Prod.fst heq
      have hx1_eq : succAboveInv b (p₁.1.symm a) (fun he => hτ₁ (by rw [← he, apply_symm_apply])) =
          succAboveInv b (p₂.1.symm a) (fun he => hτ₂ (by rw [← he, apply_symm_apply])) :=
        congrArg (fun t => t.2.1) heq
      have hx2_eq : p₁.2 = p₂.2 := congrArg (fun t => t.2.2) heq
      have hsymm_eq : p₁.1.symm a = p₂.1.symm a := by
        have := congrArg b.succAbove hx1_eq
        rwa [succAbove_succAboveInv, succAbove_succAboveInv] at this
      have hp1_eq : p₁.1 = p₂.1 := Equiv.ext fun j => by
        by_cases hjb : j = b
        · rw [hjb]
          have ha1 := switchDown_apply_x2 a b p₁.1 hτ₁ p₁.2 hx₁
          have ha2 := switchDown_apply_x2 a b p₂.1 hτ₂ p₂.2 hx₂
          rw [hσ_eq, hx2_eq] at ha1
          exact ha1.symm.trans ha2
        · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hjb
          by_cases hz1 : b.succAbove z = p₁.1.symm a
          · rw [hz1, apply_symm_apply, hsymm_eq, apply_symm_apply]
          · by_cases hz2 : z = p₁.2
            · rw [hz2]
              have h1' := switchDown_apply_x1 a b p₁.1 hτ₁ p₁.2 hx₁
              have h2' := switchDown_apply_x1 a b p₂.1 hτ₂ p₂.2 hx₂
              dsimp only at h1' h2'
              rw [← h1', hσ_eq, hx1_eq, h2', ← hx2_eq]
            · have hz1' : b.succAbove z ≠ p₂.1.symm a := by rwa [← hsymm_eq]
              have hz2' : z ≠ p₂.2 := by rwa [← hx2_eq]
              have ha1 := switchDown_apply_other a b p₁.1 hτ₁ p₁.2 z hx₁ hz1 hz2
              have ha2 := switchDown_apply_other a b p₂.1 hτ₂ p₂.2 z hx₂ hz1' hz2'
              rw [hσ_eq] at ha1
              exact ha1.symm.trans ha2
      exact Prod.ext hp1_eq hx2_eq
    -- Weight inequality on every p ∈ Pgood: wt(p.1) ≤ (2^30 / n) * wt((mapDown p).1)
    have hwt_down : ∀ p ∈ Pgood,
        (∏ j : Fin (k + 1), Q (p.1 j) j) ≤
          (2 ^ 30 / (n : ℝ)) * (∏ z : Fin k, delRowCol Q a b ((mapDown p).1 z) z) := by
      intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have hτ : p.1 b ≠ a := (Finset.mem_filter.mp h1.1).2
      have hg := (Finset.mem_filter.mp h1.2).2
      have hx2 : b.succAbove p.2 ≠ p.1.symm a := hg.1
      have hmap_fst : (mapDown p).1 = switchDownPerm a b p.1 hτ p.2 hx2 := by
        dsimp [mapDown]; rw [dif_pos ⟨hτ, hx2⟩]
      rw [hmap_fst]
      have hprod := switchDown_prod Q a b p.1 hτ p.2 hx2
      dsimp only at hprod
      let x₁ : Fin k := succAboveInv b (p.1.symm a) (fun h => hτ (by rw [← h, apply_symm_apply]))
      have hx1_eq : b.succAbove x₁ = p.1.symm a := succAbove_succAboveInv _ _ _
      have hden_ge : 1 / (4096 * (n : ℝ) ^ 2) ≤
          Q (p.1 (b.succAbove p.2)) (b.succAbove x₁) * Q (p.1 b) (b.succAbove p.2) := by
        rw [hx1_eq]
        calc 1 / (4096 * (n : ℝ) ^ 2) = (1 / (64 * (n : ℝ))) * (1 / (64 * (n : ℝ))) := by
              field_simp [ne_of_gt hn_pos]; ring
          _ ≤ Q (p.1 (b.succAbove p.2)) (p.1.symm a) * Q (p.1 b) (b.succAbove p.2) :=
              mul_le_mul hg.2.2 hg.2.1 (by positivity) (le_of_lt (hQ_pos _ _))
      have hnum_le : Q a (b.succAbove x₁) * Q (p.1 b) b * Q (p.1 (b.succAbove p.2)) (b.succAbove p.2) ≤
          2 ^ 18 / (n : ℝ) ^ 3 := by
        have h1' : Q a (b.succAbove x₁) ≤ 64 / (n : ℝ) := hH1 _ _
        have h2' : Q (p.1 b) b ≤ 64 / (n : ℝ) := hH1 _ _
        have h3' : Q (p.1 (b.succAbove p.2)) (b.succAbove p.2) ≤ 64 / (n : ℝ) := hH1 _ _
        have h12 := mul_le_mul h1' h2' (le_of_lt (hQ_pos _ _)) (by positivity)
        have h123 := mul_le_mul h12 h3' (le_of_lt (hQ_pos _ _)) (by positivity)
        calc Q a (b.succAbove x₁) * Q (p.1 b) b * Q (p.1 (b.succAbove p.2)) (b.succAbove p.2)
            ≤ (64 / (n : ℝ)) * (64 / (n : ℝ)) * (64 / (n : ℝ)) := h123
          _ = 2 ^ 18 / (n : ℝ) ^ 3 := by field_simp [ne_of_gt hn_pos]; ring
      have hwtL_pos : 0 < ∏ j : Fin (k + 1), Q (p.1 j) j := Finset.prod_pos (fun j _ => hQ_pos _ _)
      have hwtR_pos : 0 < ∏ z : Fin k, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z :=
        Finset.prod_pos (fun z _ => hQ_pos _ _)
      have hstep : (∏ j : Fin (k + 1), Q (p.1 j) j) * (1 / (4096 * (n : ℝ) ^ 2)) ≤
          (∏ z : Fin k, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z) *
            (2 ^ 18 / (n : ℝ) ^ 3) := by
        calc (∏ j, Q (p.1 j) j) * (1 / (4096 * (n : ℝ) ^ 2))
            ≤ (∏ j, Q (p.1 j) j) * (Q (p.1 (b.succAbove p.2)) (b.succAbove x₁) * Q (p.1 b) (b.succAbove p.2)) :=
              mul_le_mul_of_nonneg_left hden_ge (le_of_lt hwtL_pos)
          _ = (∏ z, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z) *
                (Q a (b.succAbove x₁) * Q (p.1 b) b * Q (p.1 (b.succAbove p.2)) (b.succAbove p.2)) := hprod
          _ ≤ (∏ z, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z) * (2 ^ 18 / (n : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hnum_le (le_of_lt hwtR_pos)
      have hmul := mul_le_mul_of_nonneg_right hstep (show (0 : ℝ) ≤ 4096 * (n : ℝ) ^ 2 by positivity)
      have hlhs : (∏ j, Q (p.1 j) j) * (1 / (4096 * (n : ℝ) ^ 2)) * (4096 * (n : ℝ) ^ 2) =
          ∏ j, Q (p.1 j) j := by field_simp [ne_of_gt hn_pos]
      have hrhs : (∏ z, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z) *
          (2 ^ 18 / (n : ℝ) ^ 3) * (4096 * (n : ℝ) ^ 2) =
          (2 ^ 30 / (n : ℝ)) * (∏ z, delRowCol Q a b (switchDownPerm a b p.1 hτ p.2 hx2 z) z) := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith
    -- Sum over Pgood: (n / 4) * ∑_{τ ∈ Tne} wt(τ) ≤ (2^30 / n) * k^2 * perm(Q^{(a,b)})
    have hTne_bound : ∑ τ ∈ Tne, (∏ j : Fin (k + 1), Q (τ j) j) ≤
        2 ^ 32 * (delRowCol Q a b).permanent := by
      have hsum_lhs : ((n : ℝ) / 4) * (∑ τ ∈ Tne, ∏ j : Fin (k + 1), Q (τ j) j) ≤
          ∑ p ∈ Pgood, ∏ j : Fin (k + 1), Q (p.1 j) j := by
        have hsplit : ∑ p ∈ Pgood, (∏ j : Fin (k + 1), Q (p.1 j) j) =
            ∑ τ ∈ Tne, ((good2 τ).card : ℝ) * (∏ j : Fin (k + 1), Q (τ j) j) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Tne)
            (fun p hp => (Finset.mem_filter.mp hp).2.1)]
          apply Finset.sum_congr rfl; intro τ hτ
          have hcard_eq : (Pgood.filter (fun p => p.1 = τ)).card = (good2 τ).card := by
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              have h1 := Finset.mem_filter.mp hp
              have h2 := (Finset.mem_filter.mp h1.1).2.2
              rwa [h1.2] at h2
            · intro p₁ hp₁ p₂ hp₂ heq
              exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
            · intro x hx
              exact ⟨(τ, x), by simp [Pgood, hτ, hx], rfl⟩
          calc ∑ p ∈ Pgood.filter (fun p => p.1 = τ), ∏ j, Q (p.1 j) j
              = ∑ _p ∈ Pgood.filter (fun p => p.1 = τ), ∏ j, Q (τ j) j :=
                Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
            _ = ((Pgood.filter (fun p => p.1 = τ)).card : ℝ) * (∏ j, Q (τ j) j) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((good2 τ).card : ℝ) * (∏ j, Q (τ j) j) := by rw [hcard_eq]
        rw [hsplit, Finset.mul_sum]
        apply Finset.sum_le_sum; intro τ hτ
        have hcardR : (n : ℝ) / 4 ≤ ((good2 τ).card : ℝ) := by
          have hR : (n : ℝ) ≤ 4 * ((good2 τ).card : ℝ) := by exact_mod_cast hgood2_card τ hτ
          linarith
        exact mul_le_mul_of_nonneg_right hcardR (le_of_lt (Finset.prod_pos (fun j _ => hQ_pos _ _)))
      have hsum_rhs : ∑ p ∈ Pgood, ∏ j : Fin (k + 1), Q (p.1 j) j ≤
          (2 ^ 30 / (n : ℝ)) * ((k : ℝ) ^ 2 * (delRowCol Q a b).permanent) := by
        calc ∑ p ∈ Pgood, ∏ j, Q (p.1 j) j
            ≤ ∑ p ∈ Pgood, (2 ^ 30 / (n : ℝ)) * (∏ z, delRowCol Q a b ((mapDown p).1 z) z) :=
              Finset.sum_le_sum (fun p hp => hwt_down p hp)
          _ = (2 ^ 30 / (n : ℝ)) * ∑ p ∈ Pgood, ∏ z, delRowCol Q a b ((mapDown p).1 z) z :=
              (Finset.mul_sum _ _ _).symm
          _ = (2 ^ 30 / (n : ℝ)) * ∑ q ∈ Pgood.image mapDown, ∏ z, delRowCol Q a b (q.1 z) z := by
              congr 1
              exact (Finset.sum_image (f := fun q : Perm (Fin k) × Fin k × Fin k => ∏ z, delRowCol Q a b (q.1 z) z) hmap_inj).symm
          _ ≤ (2 ^ 30 / (n : ℝ)) * ∑ q : Perm (Fin k) × Fin k × Fin k, ∏ z, delRowCol Q a b (q.1 z) z :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg (fun q => le_of_lt (Finset.prod_pos (fun z _ => hQ_pos _ _))))
                (by positivity)
          _ = (2 ^ 30 / (n : ℝ)) * ((k : ℝ) ^ 2 * (delRowCol Q a b).permanent) := by
              congr 1
              rw [Fintype.sum_prod_type]
              have hinner : ∀ σ : Perm (Fin k),
                  ∑ p : Fin k × Fin k, (∏ z : Fin k, delRowCol Q a b (σ z) z) =
                    (k : ℝ) ^ 2 * (∏ z : Fin k, delRowCol Q a b (σ z) z) := by
                intro σ
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
              simp_rw [hinner, ← Finset.mul_sum]; rfl
      have hk_le_n : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
        exact pow_le_pow_left₀ (by positivity) hkn 2
      have hcomb : ((n : ℝ) / 4) * (∑ τ ∈ Tne, ∏ j, Q (τ j) j) ≤
          2 ^ 30 * (n : ℝ) * (delRowCol Q a b).permanent := by
        calc ((n : ℝ) / 4) * (∑ τ ∈ Tne, ∏ j, Q (τ j) j)
            ≤ (2 ^ 30 / (n : ℝ)) * ((k : ℝ) ^ 2 * (delRowCol Q a b).permanent) := le_trans hsum_lhs hsum_rhs
          _ ≤ (2 ^ 30 / (n : ℝ)) * ((n : ℝ) ^ 2 * (delRowCol Q a b).permanent) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le_n (le_of_lt hQab_perm_pos)) (by positivity)
          _ = 2 ^ 30 * (n : ℝ) * (delRowCol Q a b).permanent := by field_simp [ne_of_gt hn_pos]
      have hmul := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ 4 / (n : ℝ) by positivity)
      have hlhs : ((n : ℝ) / 4) * (∑ τ ∈ Tne, ∏ j, Q (τ j) j) * (4 / (n : ℝ)) =
          ∑ τ ∈ Tne, ∏ j, Q (τ j) j := by field_simp [ne_of_gt hn_pos]
      have hrhs : 2 ^ 30 * (n : ℝ) * (delRowCol Q a b).permanent * (4 / (n : ℝ)) =
          2 ^ 32 * (delRowCol Q a b).permanent := by field_simp [ne_of_gt hn_pos]; ring
      linarith
    have hQab_le1 : Q a b ≤ 1 := by
      have h1 : Q a b ≤ 64 / (n : ℝ) := hH1 _ _
      have h2 : 64 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 64 ≤ n)
      linarith
    have hperm_le : Q.permanent ≤ 2 ^ 33 * (delRowCol Q a b).permanent := by
      have h1 : Q a b * (delRowCol Q a b).permanent ≤ 1 * (delRowCol Q a b).permanent :=
        mul_le_mul_of_nonneg_right hQab_le1 (le_of_lt hQab_perm_pos)
      linarith
    unfold normCofactor
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hQ_perm_pos]
    linarith
  exact ⟨hlb, hub⟩

/-! ### 3. Lemma 6.2: Dobrushin–Birkhoff Cofactor Contraction -/

/-- Contraction depth parameter `T'(n) = 128 * (4 * Nat.log 2 n + 60)`. -/
def depthT' (n : ℕ) : ℕ := 128 * (4 * Nat.log 2 n + 60)

/-- Full recursion horizon `T3(n) = 2 * T'(n)`. -/
def depthT3 (n : ℕ) : ℕ := 2 * depthT' n

private lemma pow_two_ge_linear_T3 : ∀ k : ℕ, 66 ≤ k → 2 ^ 44 * (256 * (4 * k + 60) + 2) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hlin : 256 * (4 * (j + 1) + 60) + 2 ≤ 2 * (256 * (4 * j + 60) + 2) := by omega
    have hstep : 2 ^ 44 * (256 * (4 * (j + 1) + 60) + 2) ≤
        2 * (2 ^ 44 * (256 * (4 * j + 60) + 2)) := by
      calc 2 ^ 44 * (256 * (4 * (j + 1) + 60) + 2)
          ≤ 2 ^ 44 * (2 * (256 * (4 * j + 60) + 2)) := Nat.mul_le_mul_left _ hlin
        _ = 2 * (2 ^ 44 * (256 * (4 * j + 60) + 2)) := by ring
    calc 2 ^ 44 * (256 * (4 * (j + 1) + 60) + 2)
        ≤ 2 * (2 ^ 44 * (256 * (4 * j + 60) + 2)) := hstep
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by ring

lemma depthT3_small {n : ℕ} (hn : N0_threshold ≤ n) :
    2 ^ 44 * (depthT3 n + 2) ≤ n := by
  unfold N0_threshold at hn
  have hlog_ge : 66 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h1 := pow_two_ge_linear_T3 (Nat.log 2 n) hlog_ge
  have hT : depthT3 n + 2 = 256 * (4 * Nat.log 2 n + 60) + 2 := by unfold depthT3 depthT'; ring
  rw [hT]
  exact le_trans h1 hpow_le

lemma pow_127_div_128_depthT' {n : ℕ} (hn : 1 ≤ n) :
    (127 / 128 : ℝ) ^ depthT' n ≤ 1 / (2 ^ 56 * (n : ℝ) ^ 4) := by
  have h128 : (127 / 128 : ℝ) ^ 128 ≤ 1 / 2 := by
    have h1 : (127 / 128 : ℝ) ≤ Real.exp (-1 / 128) := by
      have := Real.add_one_le_exp (-1 / 128 : ℝ); linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 128
    rw [← Real.exp_nat_mul] at h2
    have h3 : (128 : ℕ) * (-1 / 128 : ℝ) = -1 := by push_cast; ring
    rw [h3, Real.exp_neg] at h2
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h5 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    linarith [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  have hstep1 : (127 / 128 : ℝ) ^ depthT' n ≤ (1 / 2 : ℝ) ^ (4 * Nat.log 2 n + 60) := by
    unfold depthT'; rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h128 _
  have hlog : (n : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 n := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hR : (n : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
    rw [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    linarith
  have hinv_pow : (1 / 2 : ℝ) ^ Nat.log 2 n ≤ 2 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
    rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ h2pos hn_pos]
    linarith
  have hpow4 : (1 / 2 : ℝ) ^ (4 * Nat.log 2 n) ≤ 16 / (n : ℝ) ^ 4 := by
    have h1 : (1 / 2 : ℝ) ^ (4 * Nat.log 2 n) = ((1 / 2 : ℝ) ^ Nat.log 2 n) ^ 4 := by
      rw [← pow_mul, mul_comm]
    rw [h1]
    calc ((1 / 2 : ℝ) ^ Nat.log 2 n) ^ 4 ≤ (2 / (n : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hinv_pow 4
      _ = 16 / (n : ℝ) ^ 4 := by rw [div_pow]; norm_num
  have hhn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc (127 / 128 : ℝ) ^ depthT' n
      ≤ (1 / 2 : ℝ) ^ (4 * Nat.log 2 n + 60) := hstep1
    _ = (1 / 2 : ℝ) ^ (4 * Nat.log 2 n) * (1 / 2 : ℝ) ^ 60 := pow_add _ _ _
    _ ≤ (16 / (n : ℝ) ^ 4) * (1 / 2 : ℝ) ^ 60 :=
        mul_le_mul_of_nonneg_right hpow4 (by positivity)
    _ = 1 / (2 ^ 56 * (n : ℝ) ^ 4) := by field_simp [ne_of_gt hhn]; ring

/-- One-step contraction for submatrix column cofactors: if all `(k + 1) × (k + 1)` submatrices
have cofactor ratio `≤ 1 + u`, then every `(k + 2) × (k + 2)` submatrix (with `s = n - (k + 2) ≤ T3`)
has cofactor ratio `≤ 1 + (127 / 128) * u + 128 * (s + 1) / n`. -/
private lemma one_step_cofactor_contraction {n k : ℕ} (hn : N0_threshold ≤ n)
    (hk : k + 2 ≤ n) (hs : n - (k + 2) ≤ depthT3 n) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRegularDS P)
    {u : ℝ} (hu_nn : 0 ≤ u)
    (hnext : ∀ (r' c' : Fin (k + 1) → Fin n), Function.Injective r' → Function.Injective c' →
      ∀ a b₁ b₂ : Fin (k + 1),
        normCofactor (submat P r' c') a b₁ / normCofactor (submat P r' c') a b₂ ≤ 1 + u) :
    ∀ (r c : Fin (k + 2) → Fin n), Function.Injective r → Function.Injective c →
      ∀ a b₁ b₂ : Fin (k + 2),
        normCofactor (submat P r c) a b₁ / normCofactor (submat P r c) a b₂ ≤
          1 + (127 / 128 : ℝ) * u + 128 * ((n - (k + 2) + 1 : ℕ) : ℝ) / (n : ℝ) := by
  intro r c hr hc a b₁ b₂
  let s : ℕ := n - (k + 2)
  rcases hP with ⟨hP_pos, hP_symm, hP_row, hP_col, hH1, hH2, hH3⟩
  have hT3 := depthT3_small hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by unfold N0_threshold at hn; positivity
  let Q := submat P r c
  have hQ_pos : ∀ x y, 0 < Q x y := fun x y => hP_pos _ _
  by_cases hbeq : b₁ = b₂
  · subst hbeq
    rw [div_self (ne_of_gt (normCofactor_pos_of_pos hQ_pos a b₁))]
    have : (0 : ℝ) ≤ (127 / 128 : ℝ) * u + 128 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    linarith
  · have hjne : b₂ ≠ b₁ := Ne.symm hbeq
    have hsw := exact_switching_identity Q a b₂ b₁ hjne
      (ne_of_gt (permanent_pos_of_pos hQ_pos))
      (ne_of_gt (permanent_pos_of_pos (fun x y => hQ_pos _ _)))
    dsimp only at hsw
    let k' : Fin (k + 1) := succAboveInv b₂ b₁ hjne.symm
    let m : Fin (k + 1) → ℝ := fun x => normCofactor (delRowCol Q a b₂) x k'
    have hm_pos : ∀ x, 0 < m x := fun x => normCofactor_pos_of_pos (fun x' y' => hQ_pos _ _) x k'
    -- By hnext + transpose symmetry, m x₁ / m x₂ ≤ 1 + u for all x₁, x₂!
    have hm_ratio : ∀ x₁ x₂ : Fin (k + 1), m x₁ / m x₂ ≤ 1 + u := by
      intro x₁ x₂
      have htr : m x₁ / m x₂ =
          normCofactor (submat P (c ∘ b₂.succAbove) (r ∘ a.succAbove)) k' x₁ /
          normCofactor (submat P (c ∘ b₂.succAbove) (r ∘ a.succAbove)) k' x₂ := by
        dsimp [m, Q]
        rw [delRowCol_submat, ← submat_transpose_of_symm hP_symm,
          normCofactor_transpose, normCofactor_transpose]
      rw [htr]
      exact hnext (c ∘ b₂.succAbove) (r ∘ a.succAbove)
        (hc.comp Fin.succAbove_right_injective) (hr.comp Fin.succAbove_right_injective) k' x₁ x₂
    let rsub : Fin (k + 1) → Fin n := r ∘ a.succAbove
    have hrsub_inj : Function.Injective rsub := hr.comp Fin.succAbove_right_injective
    let uvec : Fin (k + 1) → ℝ := fun x => Q (a.succAbove x) b₂
    let vvec : Fin (k + 1) → ℝ := fun x => Q (a.succAbove x) b₁
    let S1 : ℝ := ∑ x : Fin (k + 1), uvec x
    let S2 : ℝ := ∑ x : Fin (k + 1), vvec x
    have hmass_bounds : ∀ col : Fin n,
        1 - 64 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ∑ x : Fin (k + 1), P (rsub x) col ∧
        ∑ x : Fin (k + 1), P (rsub x) col ≤ 1 := by
      intro col
      let img := Finset.univ.image rsub
      have hsum_img : ∑ x : Fin (k + 1), P (rsub x) col = ∑ i ∈ img, P i col :=
        (Finset.sum_image (f := fun i : Fin n => P i col) (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
      rw [hsum_img]
      have hcompl : ∑ i ∈ img, P i col + ∑ i ∈ Finset.univ \ img, P i col = 1 := by
        rw [← Finset.compl_eq_univ_sdiff]
        exact (Finset.sum_add_sum_compl img (fun i => P i col)).trans (hP_col col)
      have hcompl_card : (Finset.univ \ img).card = s + 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hrsub_inj, Finset.card_univ, Fintype.card_fin]
        dsimp [s]; omega
      have hcompl_le : ∑ i ∈ Finset.univ \ img, P i col ≤ 64 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by
        calc ∑ i ∈ Finset.univ \ img, P i col
            ≤ ∑ _i ∈ Finset.univ \ img, (64 / (n : ℝ)) := Finset.sum_le_sum (fun i _ => hH1 i col)
          _ = ((s + 1 : ℕ) : ℝ) * (64 / (n : ℝ)) := by
              rw [Finset.sum_const, hcompl_card, nsmul_eq_mul]
          _ = 64 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by ring
      have hcompl_nn : 0 ≤ ∑ i ∈ Finset.univ \ img, P i col :=
        Finset.sum_nonneg (fun i _ => le_of_lt (hP_pos i col))
      exact ⟨by linarith, by linarith⟩
    let δ : ℝ := 64 * ((s + 1 : ℕ) : ℝ) / (n : ℝ)
    have hS1 : 1 - δ ≤ S1 ∧ S1 ≤ 1 := hmass_bounds (c b₂)
    have hS2 : 1 - δ ≤ S2 ∧ S2 ≤ 1 := hmass_bounds (c b₁)
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_tiny : δ ≤ 1 / 2 ^ 36 := by
      have hs_le : 2 ^ 44 * (s + 1) ≤ n := by dsimp [s] at hs ⊢; omega
      have hR : (2 ^ 44 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      dsimp [δ]; rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith
    have hS1_pos : 0 < S1 := by linarith [hS1.1]
    have hS2_pos : 0 < S2 := by linarith [hS2.1]
    let p : Fin (k + 1) → ℝ := fun x => uvec x / S1
    let q : Fin (k + 1) → ℝ := fun x => vvec x / S2
    have hp_nn : ∀ x, 0 ≤ p x := fun x => div_nonneg (le_of_lt (hQ_pos _ _)) (le_of_lt hS1_pos)
    have hq_nn : ∀ x, 0 ≤ q x := fun x => div_nonneg (le_of_lt (hQ_pos _ _)) (le_of_lt hS2_pos)
    have hp_sum : ∑ x, p x = 1 := by
      dsimp [p]; rw [← Finset.sum_div, div_self (ne_of_gt hS1_pos)]
    have hq_sum : ∑ x, q x = 1 := by
      dsimp [q]; rw [← Finset.sum_div, div_self (ne_of_gt hS2_pos)]
    have htv_le : (1 / 2 : ℝ) * ∑ x : Fin (k + 1), |p x - q x| ≤ 251 / 256 + δ := by
      have hpt : ∀ x : Fin (k + 1), |p x - q x| ≤
          |uvec x - vvec x| + uvec x * (1 / S1 - 1) + vvec x * (1 / S2 - 1) := by
        intro x
        have heq : p x - q x = (uvec x - vvec x) + uvec x * (1 / S1 - 1) + (-(vvec x * (1 / S2 - 1))) := by
          dsimp [p, q]; field_simp [ne_of_gt hS1_pos, ne_of_gt hS2_pos]; ring
        rw [heq]
        have h1 : 0 ≤ uvec x * (1 / S1 - 1) := by
          have : 1 ≤ 1 / S1 := (one_le_div hS1_pos).mpr hS1.2
          exact mul_nonneg (le_of_lt (hQ_pos _ _)) (by linarith)
        have h2 : 0 ≤ vvec x * (1 / S2 - 1) := by
          have : 1 ≤ 1 / S2 := (one_le_div hS2_pos).mpr hS2.2
          exact mul_nonneg (le_of_lt (hQ_pos _ _)) (by linarith)
        have htri := le_trans
          (abs_add_le ((uvec x - vvec x) + uvec x * (1 / S1 - 1)) (-(vvec x * (1 / S2 - 1))))
          (add_le_add (abs_add_le (uvec x - vvec x) (uvec x * (1 / S1 - 1))) le_rfl)
        rw [abs_neg, abs_of_nonneg h1, abs_of_nonneg h2] at htri
        exact htri
      have huv_sum : ∑ x : Fin (k + 1), |uvec x - vvec x| ≤ 2 * (251 / 256 : ℝ) := by
        have himg : ∑ x : Fin (k + 1), |uvec x - vvec x| =
            ∑ i ∈ Finset.univ.image rsub, |P i (c b₂) - P i (c b₁)| :=
          (Finset.sum_image (f := fun i : Fin n => |P i (c b₂) - P i (c b₁)|)
            (fun x₁ _ x₂ _ h => hrsub_inj h)).symm
        rw [himg]
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image rsub)
          (f := fun i : Fin n => |P i (c b₂) - P i (c b₁)|) (fun _ => abs_nonneg _)
        have htvP := hH2 (c b₂) (c b₁)
        unfold colTV at htvP
        linarith
      have hsum_pq : ∑ x : Fin (k + 1), |p x - q x| ≤ 2 * (251 / 256 : ℝ) + (1 - S1) + (1 - S2) := by
        calc ∑ x, |p x - q x|
            ≤ ∑ x, (|uvec x - vvec x| + uvec x * (1 / S1 - 1) + vvec x * (1 / S2 - 1)) :=
              Finset.sum_le_sum (fun x _ => hpt x)
          _ = (∑ x, |uvec x - vvec x|) + S1 * (1 / S1 - 1) + S2 * (1 / S2 - 1) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
          _ = (∑ x, |uvec x - vvec x|) + (1 - S1) + (1 - S2) := by
              field_simp [ne_of_gt hS1_pos, ne_of_gt hS2_pos]
          _ ≤ 2 * (251 / 256 : ℝ) + (1 - S1) + (1 - S2) := by linarith
      linarith [hS1.1, hS2.1]
    obtain ⟨x_min, _, hx_min⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    have hbirk := birkhoff_projective_contraction p q m hp_nn hq_nn hp_sum hq_sum
      (hm_pos x_min) (by linarith : 1 ≤ 1 + u) (fun x => hx_min x (Finset.mem_univ _))
      (fun x => by
        have h := hm_ratio x x_min
        rwa [div_le_iff₀ (hm_pos x_min)] at h)
    have hinner : (∑ x, p x * m x) / (∑ x, q x * m x) ≤ 1 + (251 / 256 + δ) * u := by
      have h1 : ((1 / 2 : ℝ) * ∑ x, |p x - q x|) * ((1 + u) - 1) ≤ (251 / 256 + δ) * u := by
        rw [add_sub_cancel_left]; exact mul_le_mul_of_nonneg_right htv_le hu_nn
      linarith
    have hfactor : normCofactor Q a b₁ / normCofactor Q a b₂ =
        (S1 / S2) * ((∑ x, p x * m x) / (∑ x, q x * m x)) := by
      rw [hsw]
      have hnum : ∑ x, uvec x * m x = S1 * ∑ x, p x * m x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        dsimp [p]; field_simp [ne_of_gt hS1_pos]
      have hden : ∑ x, vvec x * m x = S2 * ∑ x, q x * m x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        dsimp [q]; field_simp [ne_of_gt hS2_pos]
      change (∑ x, uvec x * m x) / (∑ x, vvec x * m x) = _
      rw [hnum, hden]
      have hq_m_pos : 0 < ∑ x, q x * m x :=
        Finset.sum_pos (fun x _ => mul_pos (div_pos (hQ_pos _ _) hS2_pos) (hm_pos x)) Finset.univ_nonempty
      field_simp [ne_of_gt hS1_pos, ne_of_gt hS2_pos, ne_of_gt hq_m_pos]
    have hδ2_le : δ ^ 2 ≤ (1 / 2 ^ 36 : ℝ) * δ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hδ_tiny hδ_nn
    have hSratio : S1 / S2 ≤ 1 + 2 * δ := by
      rw [div_le_iff₀ hS2_pos]
      have h1 := mul_le_mul_of_nonneg_left hS2.1 (by linarith : (0 : ℝ) ≤ 1 + 2 * δ)
      have hid : (1 + 2 * δ) * (1 - δ) = 1 + δ - 2 * δ ^ 2 := by ring
      linarith [hS1.2]
    have hq_m_nn : 0 ≤ (∑ x, p x * m x) / (∑ x, q x * m x) :=
      div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hp_nn x) (le_of_lt (hm_pos x))))
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hq_nn x) (le_of_lt (hm_pos x))))
    have hprod_le : normCofactor Q a b₁ / normCofactor Q a b₂ ≤
        (1 + 2 * δ) * (1 + (251 / 256 + δ) * u) := by
      rw [hfactor]
      exact mul_le_mul hSratio hinner hq_m_nn (by linarith)
    have hθ_le : (1 + 2 * δ) * (251 / 256 + δ) ≤ 127 / 128 := by
      have hid : (1 + 2 * δ) * (251 / 256 + δ) = 251 / 256 + (379 / 128) * δ + 2 * δ ^ 2 := by ring
      linarith
    have h2δ : 2 * δ = 128 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by dsimp [δ]; ring
    have hexp : (1 + 2 * δ) * (1 + (251 / 256 + δ) * u) =
        1 + ((1 + 2 * δ) * (251 / 256 + δ)) * u + 2 * δ := by ring
    rw [hexp] at hprod_le
    have hmu := mul_le_mul_of_nonneg_right hθ_le hu_nn
    linarith

/-- Exact closed-form induction along the recursion horizon `d = 0, 1, ..., T3`
where `k + 1 = n - (T3 - d)` (so `s = T3 - d` deleted rows/cols):
`normCofactor Q a b₁ / normCofactor Q a b₂ ≤ 1 + (127/128)^d * 2^53 + 2^14 * (s + 128) / n`. -/
private lemma cofactor_contraction_induction {n : ℕ} (hn : N0_threshold ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRegularDS P) :
    ∀ (d k : ℕ), d ≤ depthT3 n → k + 1 + (depthT3 n - d) = n →
      ∀ (r c : Fin (k + 1) → Fin n), Function.Injective r → Function.Injective c →
        ∀ a b₁ b₂ : Fin (k + 1),
          normCofactor (submat P r c) a b₁ / normCofactor (submat P r c) a b₂ ≤
            1 + (127 / 128 : ℝ) ^ d * 2 ^ 53 + 2 ^ 14 * (((depthT3 n - d) + 128 : ℕ) : ℝ) / (n : ℝ) := by
  intro d
  have hT3 := depthT3_small hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by unfold N0_threshold at hn; positivity
  induction d with
  | zero =>
    intro k _ hk r c hr hc a b₁ b₂
    have h100 : 100 ≤ n := by unfold N0_threshold at hn; omega
    have hb1 := crude_submatrix_bounds h100 hP (by omega) (by omega) r c hr hc a b₁
    have hb2 := crude_submatrix_bounds h100 hP (by omega) (by omega) r c hr hc a b₂
    have hpos2 : 0 < normCofactor (submat P r c) a b₂ := by
      linarith [hb2.1, show (0 : ℝ) < (2 ^ 33 : ℝ)⁻¹ by positivity]
    have hcrude : normCofactor (submat P r c) a b₁ / normCofactor (submat P r c) a b₂ ≤ 2 ^ 53 := by
      rw [div_le_iff₀ hpos2]
      calc normCofactor (submat P r c) a b₁ ≤ 2 ^ 20 := hb1.2
        _ = 2 ^ 53 * (2 ^ 33 : ℝ)⁻¹ := by norm_num
        _ ≤ 2 ^ 53 * normCofactor (submat P r c) a b₂ := mul_le_mul_of_nonneg_left hb2.1 (by positivity)
    simp only [pow_zero, one_mul]
    have hnn : 0 ≤ 2 ^ 14 * (((depthT3 n - 0) + 128 : ℕ) : ℝ) / (n : ℝ) := by positivity
    linarith
  | succ d' ih =>
    intro k hd' hk r c hr hc a b₁ b₂
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by unfold N0_threshold at hn; omega⟩
    have hs_eq : n - (k' + 2) = depthT3 n - (d' + 1) := by omega
    have hs_succ : depthT3 n - d' = (depthT3 n - (d' + 1)) + 1 := by omega
    have hk'_eq : k' + 1 + (depthT3 n - d') = n := by omega
    let u : ℝ := (127 / 128 : ℝ) ^ d' * 2 ^ 53 + 2 ^ 14 * (((depthT3 n - d') + 128 : ℕ) : ℝ) / (n : ℝ)
    have hnext := ih k' (by omega) hk'_eq
    have hstep := one_step_cofactor_contraction hn (by omega : k' + 2 ≤ n) (by omega) hP
      (by positivity : 0 ≤ u)
      (fun r' c' hr' hc' a' b₁' b₂' => by dsimp [u]; linarith [hnext r' c' hr' hc' a' b₁' b₂'])
      r c hr hc a b₁ b₂
    rw [hs_eq] at hstep
    have halg : (127 / 128 : ℝ) * u + 128 * (((depthT3 n - (d' + 1)) + 1 : ℕ) : ℝ) / (n : ℝ) =
        (127 / 128 : ℝ) ^ (d' + 1) * 2 ^ 53 + 2 ^ 14 * (((depthT3 n - (d' + 1)) + 128 : ℕ) : ℝ) / (n : ℝ) := by
      dsimp [u]; rw [hs_succ]; push_cast; rw [pow_succ]; ring
    linarith

/-- **Lemma 6.2 (Cofactor Contraction Bound)**:
For any `P` satisfying `IsRegularDS P` with `N0_threshold ≤ n`, any `(k + 1) × (k + 1)` submatrix
`Q = submat P r c` (`r, c` injective, `s = n - (k + 1) ≤ depthT' n + 1`):
1. Column cofactor ratio: `normCofactor Q a b₁ / normCofactor Q a b₂ ≤ 1 + 2^22 * (s + 1) / n`,
2. Row cofactor ratio: `normCofactor Q a₁ b / normCofactor Q a₂ b ≤ 1 + 2^22 * (s + 1) / n`,
3. Entrywise bounds: `15 / 16 ≤ normCofactor Q a b ≤ 17 / 16`. -/
theorem cofactor_contraction_bound {n k : ℕ} (hn : N0_threshold ≤ n)
    (hk : k + 1 ≤ n) (hs : n - (k + 1) ≤ depthT' n + 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRegularDS P)
    (r c : Fin (k + 1) → Fin n) (hr : Function.Injective r) (hc : Function.Injective c) :
    let s : ℕ := n - (k + 1)
    (∀ a b₁ b₂ : Fin (k + 1),
      normCofactor (submat P r c) a b₁ / normCofactor (submat P r c) a b₂ ≤
        1 + 2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    (∀ a₁ a₂ b : Fin (k + 1),
      normCofactor (submat P r c) a₁ b / normCofactor (submat P r c) a₂ b ≤
        1 + 2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    (∀ a b : Fin (k + 1), (15 / 16 : ℝ) ≤ normCofactor (submat P r c) a b ∧
      normCofactor (submat P r c) a b ≤ 17 / 16) := by
  intro s
  have hT3 := depthT3_small hn
  have hn1 : 1 ≤ n := by unfold N0_threshold at hn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hT'_ge1 : 1 ≤ depthT' n := by unfold depthT'; omega
  have hs_le_T3 : s ≤ depthT3 n := by unfold depthT3; dsimp [s] at hs ⊢; omega
  have hd_ge : depthT' n - 1 ≤ depthT3 n - s := by unfold depthT3; omega
  have hdecay : (127 / 128 : ℝ) ^ (depthT3 n - s) * 2 ^ 53 ≤ 1 / (n : ℝ) := by
    have hpow_le : (127 / 128 : ℝ) ^ (depthT3 n - s) ≤ (127 / 128 : ℝ) ^ (depthT' n - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge
    have hT'_pos : 1 ≤ depthT' n := hT'_ge1
    have hmul128 : (127 / 128 : ℝ) ^ (depthT' n - 1) = (128 / 127 : ℝ) * (127 / 128 : ℝ) ^ depthT' n := by
      have h1 : depthT' n = (depthT' n - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ]
      ring
    have hbound := pow_127_div_128_depthT' hn1
    have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ h1
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hn_pos)
        _ = (n : ℝ) ^ 4 := by ring
    calc (127 / 128 : ℝ) ^ (depthT3 n - s) * 2 ^ 53
        ≤ (127 / 128 : ℝ) ^ (depthT' n - 1) * 2 ^ 53 := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (128 / 127 : ℝ) * (127 / 128 : ℝ) ^ depthT' n * 2 ^ 53 := by rw [hmul128]
      _ ≤ (128 / 127 : ℝ) * (1 / (2 ^ 56 * (n : ℝ) ^ 4)) * 2 ^ 53 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
      _ = (128 / (127 * 8)) * (1 / (n : ℝ) ^ 4) := by field_simp [ne_of_gt hn_pos]; ring
      _ ≤ 1 * (1 / (n : ℝ)) := by
          apply mul_le_mul (by norm_num) _ (by positivity) (by norm_num)
          exact div_le_div_of_nonneg_left (by norm_num) hn_pos hn4
      _ = 1 / (n : ℝ) := one_mul _
  have hcol_ratio : ∀ (r' c' : Fin (k + 1) → Fin n), Function.Injective r' → Function.Injective c' →
      ∀ a b₁ b₂ : Fin (k + 1),
        normCofactor (submat P r' c') a b₁ / normCofactor (submat P r' c') a b₂ ≤
          1 + 2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by
    intro r' c' hr' hc' a b₁ b₂
    have hsub_eq : depthT3 n - (depthT3 n - s) = s := Nat.sub_sub_self hs_le_T3
    have hind := cofactor_contraction_induction hn hP (depthT3 n - s) k (Nat.sub_le _ _)
      (by rw [hsub_eq]; dsimp [s]; omega) r' c' hr' hc' a b₁ b₂
    rw [hsub_eq] at hind
    have h2 : 2 ^ 14 * ((s + 128 : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) ≤
        2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      push_cast; linarith
    linarith
  have h1 := hcol_ratio r c hr hc
  have h2 : ∀ a₁ a₂ b : Fin (k + 1),
      normCofactor (submat P r c) a₁ b / normCofactor (submat P r c) a₂ b ≤
        1 + 2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) := by
    intro a₁ a₂ b
    have htr := hcol_ratio c r hc hr b a₁ a₂
    rwa [← submat_transpose_of_symm hP.2.1, normCofactor_transpose, normCofactor_transpose] at htr
  -- Entrywise bounds 15/16 ≤ normCofactor Q a b ≤ 17/16
  have h3 : ∀ a b : Fin (k + 1),
      (15 / 16 : ℝ) ≤ normCofactor (submat P r c) a b ∧ normCofactor (submat P r c) a b ≤ 17 / 16 := by
    intro a b
    have hrat_le : 2 ^ 22 * ((s + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 64 := by
      have hs_le : 2 ^ 44 * (s + 1) ≤ n := by omega
      have hR : (2 ^ 44 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hrow_bounds : (63 / 64 : ℝ) ≤ ∑ j : Fin (k + 1), submat P r c a j ∧
        ∑ j : Fin (k + 1), submat P r c a j ≤ 1 := by
      have hsum_img : ∑ j : Fin (k + 1), submat P r c a j = ∑ j ∈ Finset.univ.image c, P (r a) j :=
        (Finset.sum_image (f := fun j : Fin n => P (r a) j) (fun x₁ _ x₂ _ h => hc h)).symm
      rw [hsum_img]
      have hcompl : ∑ j ∈ Finset.univ.image c, P (r a) j +
          ∑ j ∈ Finset.univ \ Finset.univ.image c, P (r a) j = 1 := by
        rw [← Finset.compl_eq_univ_sdiff]
        exact (Finset.sum_add_sum_compl (Finset.univ.image c) (fun j => P (r a) j)).trans (hP.2.2.1 (r a))
      have hcard : (Finset.univ \ Finset.univ.image c).card = s := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
      have hle : ∑ j ∈ Finset.univ \ Finset.univ.image c, P (r a) j ≤ 64 * (s : ℝ) / (n : ℝ) := by
        calc ∑ j ∈ Finset.univ \ Finset.univ.image c, P (r a) j
            ≤ ∑ _j ∈ Finset.univ \ Finset.univ.image c, (64 / (n : ℝ)) :=
              Finset.sum_le_sum (fun j _ => hP.2.2.2.2.1 (r a) j)
          _ = 64 * (s : ℝ) / (n : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      have h64 : 64 * (s : ℝ) / (n : ℝ) ≤ 1 / 64 := by
        have hs_le : 2 ^ 44 * (s + 1) ≤ n := by omega
        have hR : (2 ^ 44 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; push_cast at hR; linarith
      have hnn : 0 ≤ ∑ j ∈ Finset.univ \ Finset.univ.image c, P (r a) j :=
        Finset.sum_nonneg (fun j _ => le_of_lt (hP.1 _ _))
      exact ⟨by linarith, by linarith⟩
    have hlap : ∑ j : Fin (k + 1), submat P r c a j * normCofactor (submat P r c) a j = 1 :=
      sum_mul_normCofactor_row (ne_of_gt (permanent_pos_of_pos (fun x y => hP.1 _ _))) a
    have hM_pos : ∀ j : Fin (k + 1), 0 < normCofactor (submat P r c) a j :=
      fun j => normCofactor_pos_of_pos (fun x y => hP.1 _ _) a j
    have hhi_rat : ∀ j, normCofactor (submat P r c) a j ≤ (65 / 64 : ℝ) * normCofactor (submat P r c) a b := by
      intro j
      have h := h1 a j b
      rw [div_le_iff₀ (hM_pos b)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hM_pos b)))
    have hlo_rat : ∀ j, normCofactor (submat P r c) a b ≤ (65 / 64 : ℝ) * normCofactor (submat P r c) a j := by
      intro j
      have h := h1 a b j
      rw [div_le_iff₀ (hM_pos j)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hM_pos j)))
    have hlo_sum : 1 ≤ (65 / 64 : ℝ) * normCofactor (submat P r c) a b * (∑ j, submat P r c a j) := by
      calc (1 : ℝ) = ∑ j, submat P r c a j * normCofactor (submat P r c) a j := hlap.symm
        _ ≤ ∑ j, submat P r c a j * ((65 / 64 : ℝ) * normCofactor (submat P r c) a b) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hhi_rat j) (le_of_lt (hP.1 _ _)))
        _ = (65 / 64 : ℝ) * normCofactor (submat P r c) a b * (∑ j, submat P r c a j) := by
            rw [← Finset.sum_mul]; ring
    have hhi_sum : normCofactor (submat P r c) a b * (∑ j, submat P r c a j) ≤ 65 / 64 := by
      calc normCofactor (submat P r c) a b * (∑ j, submat P r c a j)
          = ∑ j, submat P r c a j * normCofactor (submat P r c) a b := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ j, submat P r c a j * ((65 / 64 : ℝ) * normCofactor (submat P r c) a j) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hlo_rat j) (le_of_lt (hP.1 _ _)))
        _ = (65 / 64 : ℝ) * ∑ j, submat P r c a j * normCofactor (submat P r c) a j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 65 / 64 := by rw [hlap, mul_one]
    have hlo_final : (15 / 16 : ℝ) ≤ normCofactor (submat P r c) a b := by
      have h1' := mul_le_mul_of_nonneg_left hrow_bounds.2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 65 / 64) (le_of_lt (hM_pos b)))
      linarith
    have hhi_final : normCofactor (submat P r c) a b ≤ 17 / 16 := by
      have h1' := mul_le_mul_of_nonneg_left hrow_bounds.1 (le_of_lt (hM_pos b))
      linarith
    exact ⟨hlo_final, hhi_final⟩
  exact ⟨h1, h2, h3⟩

/-- **Corollary at `s = 0` (`normCofactor_sub_one_le`)**:
For any `P` satisfying `IsRegularDS P` with `N0_threshold ≤ m + 1`, every normalized cofactor satisfies
`|normCofactor P i j - 1| ≤ 2 ^ 22 / (m + 1)`. -/
theorem normCofactor_sub_one_le {m : ℕ} (hm : N0_threshold ≤ m + 1)
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hP : IsRegularDS P) (i j : Fin (m + 1)) :
    |normCofactor P i j - 1| ≤ 2 ^ 22 / ((m + 1 : ℕ) : ℝ) := by
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub_eq : submat P (id : Fin (m + 1) → Fin (m + 1)) (id : Fin (m + 1) → Fin (m + 1)) = P := rfl
  have h62 := cofactor_contraction_bound (n := m + 1) (k := m) hm (le_refl _) (by omega) hP
    id id Function.injective_id Function.injective_id
  have hratio : ∀ j₁ j₂ : Fin (m + 1), normCofactor P i j₁ / normCofactor P i j₂ ≤ 1 + 2 ^ 22 / (n : ℝ) := by
    intro j₁ j₂
    have h := h62.1 i j₁ j₂
    have hsub0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
    simpa only [hsub_eq, hsub0, Nat.zero_add, Nat.cast_one, mul_one] using h
  have hM_pos : ∀ k : Fin (m + 1), 0 < normCofactor P i k :=
    fun k => normCofactor_pos_of_pos hP.1 i k
  have hlap : ∑ k : Fin (m + 1), P i k * normCofactor P i k = 1 :=
    sum_mul_normCofactor_row (ne_of_gt (permanent_pos_of_pos hP.1)) i
  have hrow : ∑ k : Fin (m + 1), P i k = 1 := hP.2.2.1 i
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (normCofactor P i) Finset.univ_nonempty
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (normCofactor P i) Finset.univ_nonempty
  have hmin_le1 : normCofactor P i j_min ≤ 1 := by
    have h1 : normCofactor P i j_min * (∑ k, P i k) ≤ ∑ k, P i k * normCofactor P i k := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k _
      rw [mul_comm (normCofactor P i j_min)]
      exact mul_le_mul_of_nonneg_left (hj_min k (Finset.mem_univ _)) (le_of_lt (hP.1 i k))
    rw [hrow, hlap, mul_one] at h1; exact h1
  have hmax_ge1 : 1 ≤ normCofactor P i j_max := by
    have h1 : ∑ k, P i k * normCofactor P i k ≤ normCofactor P i j_max * (∑ k, P i k) := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k _
      rw [mul_comm (normCofactor P i j_max)]
      exact mul_le_mul_of_nonneg_left (hj_max k (Finset.mem_univ _)) (le_of_lt (hP.1 i k))
    rw [hrow, hlap, mul_one] at h1; exact h1
  have hrat_mm := hratio j_max j_min
  rw [div_le_iff₀ (hM_pos j_min)] at hrat_mm
  have hub : normCofactor P i j ≤ 1 + 2 ^ 22 / (n : ℝ) := by
    calc normCofactor P i j ≤ normCofactor P i j_max := hj_max j (Finset.mem_univ _)
      _ ≤ (1 + 2 ^ 22 / (n : ℝ)) * normCofactor P i j_min := hrat_mm
      _ ≤ (1 + 2 ^ 22 / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hmin_le1 (by positivity)
      _ = 1 + 2 ^ 22 / (n : ℝ) := mul_one _
  have hlb : 1 - 2 ^ 22 / (n : ℝ) ≤ normCofactor P i j := by
    have h1 : 1 ≤ (1 + 2 ^ 22 / (n : ℝ)) * normCofactor P i j_min := le_trans hmax_ge1 hrat_mm
    have h2 : 1 - 2 ^ 22 / (n : ℝ) ≤ normCofactor P i j_min := by
      have hmul := mul_le_mul_of_nonneg_left hmin_le1 (show (0 : ℝ) ≤ 2 ^ 22 / (n : ℝ) by positivity)
      linarith
    exact le_trans h2 (hj_min j (Finset.mem_univ _))
  dsimp [n] at hub hlb
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end ToeplitzPerm
