/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramPseudodeterminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical tests for Gram pseudodeterminants

For a rank-two matrix, compute the nonzero eigenvalues from the characteristic polynomial
and, independently, compute every two-by-two minor. Compare both calculations with the public
identity. Further examples distinguish repeated roots from distinct roots and test rank zero
with both nonempty and empty ambient index types.
-/

namespace Matrix.GramPseudodeterminant.Tests

open Polynomial Set.powersetCard
open scoped Matrix

private theorem colHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (Aᵀ * A).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A

private theorem rowHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (A * Aᵀ).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self A

private def rectangular : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; 1, 1, 2; 0, 0, 0]

private theorem right_gram : rectangularᵀ * rectangular = !![2, 1, 3; 1, 2, 3; 3, 3, 6] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, transpose_apply, rectangular]

private theorem rectangular_right_charpoly :
    (rectangularᵀ * rectangular).charpoly = X * (X - C 1) * (X - C 9) := by
  rw [right_gram, Matrix.charpoly, det_fin_three]
  norm_num [charmatrix_apply, diagonal_apply, C_ofNat]
  ring

private theorem rectangular_left_charpoly :
    (rectangular * rectangularᵀ).charpoly = X * (X * (X - C 1) * (X - C 9)) := by
  rw [charpoly_mul_comm_of_le _ _ (by simp), rectangular_right_charpoly]
  norm_num

private theorem right_roots :
    (rectangularᵀ * rectangular).charpoly.roots = ({0} + {1} + {9} : Multiset ℝ) := by
  rw [rectangular_right_charpoly]
  simp only [roots_mul (mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X,
    roots_X_sub_C]

private theorem left_roots :
    (rectangular * rectangularᵀ).charpoly.roots = ({0} + ({0} + {1} + {9}) : Multiset ℝ) := by
  rw [charpoly_mul_comm_of_le _ _ (by simp)]
  norm_num only [Fintype.card_fin, Nat.reduceSub, pow_one]
  rw [roots_mul (mul_ne_zero X_ne_zero (charpoly_monic _).ne_zero), roots_X, right_roots]

private theorem nonzero_roots {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) : M.charpoly.roots.filter (· ≠ 0) =
      ((Finset.univ.filter fun i ↦ h.eigenvalues i ≠ 0).val.map h.eigenvalues) := by
  rw [h.roots_charpoly_eq_eigenvalues, Multiset.filter_map]
  rfl

private theorem pdet_via_roots {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) : h.pseudoDeterminant = (M.charpoly.roots.filter (· ≠ 0)).prod := by
  rw [nonzero_roots h]
  rfl

private theorem rectangular_rank : rectangular.rank = 2 := by
  let h := colHermitian rectangular
  have hc := congrArg Multiset.card (nonzero_roots h)
  rw [right_roots] at hc
  rw [← rank_transpose_mul_self rectangular, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  norm_num [Multiset.filter_singleton] at hc
  exact hc.symm

-- The two ordinary determinants vanish, but the pseudodeterminants are both nine.
example : (rectangularᵀ * rectangular).det = 0 ∧ (rectangular * rectangularᵀ).det = 0 := by
  constructor <;> rw [det_eq_sign_charpoly_coeff]
  · rw [rectangular_right_charpoly, mul_assoc]
    simp
  · rw [rectangular_left_charpoly]
    simp

private theorem rectangular_right_pdet : (colHermitian rectangular).pseudoDeterminant = 9 := by
  rw [pdet_via_roots, right_roots]
  norm_num [Multiset.filter_singleton]

example : (rowHermitian rectangular).pseudoDeterminant = 9 := by
  rw [pdet_via_roots, left_roots]
  norm_num [Multiset.filter_singleton]

private def rowPairs : Fin 6 → Fin 2 → Fin 4 :=
  ![![0, 1], ![0, 2], ![1, 2], ![0, 3], ![1, 3], ![2, 3]]

private def colPairs : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![0, 2], ![1, 2]]

private theorem card_choices (n k : ℕ) :
    Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Reindex a sum over two-element subsets by a list of distinct increasing pairs of the
correct length. Bijectivity checks that no summand was missed or counted twice. -/
private theorem sum_pairs {m n : ℕ} (pairs : Fin m → Fin 2 → Fin n)
    (hord : ∀ i, pairs i 0 < pairs i 1) (hinj : Function.Injective pairs)
    (hcard : m = n.choose 2) (f : (Fin 2 → Fin n) → ℝ) :
    (∑ s : Set.powersetCard (Fin n) 2, f (ofFinEmbEquiv.symm s)) = ∑ i, f (pairs i) := by
  let emb (i : Fin m) : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono (pairs i) <|
    Fin.strictMono_iff_lt_succ.mpr (fun j ↦ by fin_cases j; exact hord i)
  let pick (i : Fin m) : Set.powersetCard (Fin n) 2 := ofFinEmbEquiv (emb i)
  have hb : Function.Bijective pick := (Fintype.bijective_iff_injective_and_card pick).mpr ⟨
    fun i j hij ↦ hinj (congrArg DFunLike.coe (ofFinEmbEquiv.injective hij)), by
      simpa only [Fintype.card_fin, card_choices] using hcard⟩
  rw [← (Equiv.ofBijective pick hb).sum_comp]
  simp only [Equiv.ofBijective_apply, pick, Equiv.symm_apply_apply]
  rfl

private theorem minor_table (i : Fin 6) (j : Fin 3) :
    (rectangular.submatrix (rowPairs i) (colPairs j)).det =
      !![1, 1, -1; 1, 1, -1; -1, -1, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0] i j := by
  rw [det_fin_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [submatrix_apply, rectangular, rowPairs, colPairs]

private theorem rectangular_minor_sum :
    (∑ s : Set.powersetCard (Fin 4) 2, ∑ t : Set.powersetCard (Fin 3) 2,
      (compound 2 rectangular s t) ^ 2) = 9 := by
  simp only [compound_apply]
  rw [sum_pairs rowPairs (by decide) (by intro i j; revert j i; decide) (by decide)
    (fun r ↦ ∑ t : Set.powersetCard (Fin 3) 2,
      (rectangular.submatrix r (ofFinEmbEquiv.symm t)).det ^ 2)]
  trans ∑ i, ∑ j, (rectangular.submatrix (rowPairs i) (colPairs j)).det ^ 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_pairs colPairs (by decide) (by intro a b; revert a b; decide) (by decide)
      (fun c ↦ (rectangular.submatrix (rowPairs i) c).det ^ 2)
  · simp_rw [minor_table]
    norm_num [Fin.sum_univ_succ]

-- Use the two positive-rank conclusions separately, with independently computed numbers.
example : (rowHermitian rectangular).pseudoDeterminant = 9 ∧
    (colHermitian rectangular).pseudoDeterminant = 9 := by
  obtain ⟨hGrams, hMinors, _⟩ :=
    gram_pseudodeterminant_eq_sum_sq_minors rectangular rectangular_rank
  exact ⟨hGrams.symm.trans rectangular_right_pdet, hMinors.trans rectangular_minor_sum⟩

private def repeated : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 2, 0]

private theorem repeated_charpoly :
    (repeatedᵀ * repeated).charpoly = (X - C 4) ^ 2 * X := by
  simp [repeated, diagonal_mul_diagonal, charpoly_diagonal, Fin.prod_univ_succ, C_ofNat]
  ring

private theorem repeated_nonzero_roots :
    (repeatedᵀ * repeated).charpoly.roots.filter (· ≠ 0) = ({4} + {4} : Multiset ℝ) := by
  rw [repeated_charpoly, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) X_ne_zero),
    roots_pow, roots_X_sub_C, roots_X, two_nsmul]
  norm_num [Multiset.filter_singleton]

private theorem repeated_pdet : (colHermitian repeated).pseudoDeterminant = 16 := by
  rw [pdet_via_roots, repeated_nonzero_roots]
  norm_num

private theorem repeated_distinct_product :
    (∏ r ∈ ((repeatedᵀ * repeated).charpoly.roots.filter (· ≠ 0)).toFinset, r) = 4 := by
  rw [repeated_nonzero_roots]
  simp

private theorem repeated_pdet_ne_distinct_product :
    (colHermitian repeated).pseudoDeterminant ≠
      ∏ r ∈ ((repeatedᵀ * repeated).charpoly.roots.filter (· ≠ 0)).toFinset, r := by
  rw [repeated_pdet, repeated_distinct_product]
  norm_num

-- In rank zero, omitting all zero eigenvalues leaves the empty product.
example : (colHermitian (0 : Matrix (Fin 4) (Fin 3) ℝ)).pseudoDeterminant = 1 := by
  let h := colHermitian (0 : Matrix (Fin 4) (Fin 3) ℝ)
  have hz : h.eigenvalues = 0 := h.eigenvalues_eq_zero_iff.mpr (by simp)
  change (∏ i with h.eigenvalues i ≠ 0, h.eigenvalues i) = 1
  rw [hz]
  simp

private theorem empty_minor_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ s : Set.powersetCard (Fin m) 0, ∑ t : Set.powersetCard (Fin n) 0,
      (compound 0 A s t) ^ 2) = 1 := by
  simp only [compound_zero_apply, one_pow, Finset.sum_const, Finset.card_univ, card_choices,
    Nat.choose_zero_right, one_nsmul]

-- Check the rank-zero implication itself rather than deriving it only from the minor sum.
example : (rowHermitian (0 : Matrix (Fin 4) (Fin 3) ℝ)).pseudoDeterminant = 1 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := 0
  obtain ⟨hGrams, _, hZero⟩ := gram_pseudodeterminant_eq_sum_sq_minors A (k := 0) (by simp [A])
  exact hGrams.symm.trans (hZero rfl)

-- The column Gram matrix of a matrix with no columns is genuinely `0 × 0`.
example (A : Matrix (Fin 3) (Fin 0) ℝ) : (colHermitian A).pseudoDeterminant = 1 ∧
    (rowHermitian A).pseudoDeterminant = 1 := by
  have hk : A.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using A.rank_le_card_width)
  obtain ⟨hGrams, hMinors, hZero⟩ := gram_pseudodeterminant_eq_sum_sq_minors A hk
  exact ⟨hZero rfl, hGrams.symm.trans (hMinors.trans (empty_minor_sum A))⟩

end Matrix.GramPseudodeterminant.Tests
