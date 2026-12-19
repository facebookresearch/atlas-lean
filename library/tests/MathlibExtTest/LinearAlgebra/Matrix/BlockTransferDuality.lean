/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BlockTransferDuality
import Mathlib.Tactic

noncomputable section
namespace BlockTransferTest
open Matrix Matrix.BlockTransfer Finset
open scoped Matrix BigOperators Kronecker

private abbrev S := Matrix (Fin 1) (Fin 1) ℂ

private abbrev A (j : Fin 3) : S := (![1, 2, 3] : Fin 3 → ℂ) j • 1

private abbrev B (j : Fin 3) : S := (![2, 1, 1] : Fin 3 → ℂ) j • 1

private abbrev C (_ : Fin 3) : S := 1

private def single : Fin 3 ≃ Fin 3 × Fin 1 where
  toFun i := (i, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private lemma scalarMatrix (z : ℂ) :
    (cyclicMatrix A B C z).submatrix single single = !![1, 2, z⁻¹; 1, 2, 1; z, 1, 3] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [single, cyclicMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      A, B, C, Matrix.one_apply, Matrix.diagonal, finRotate_apply] <;>
    norm_num [Fin.sum_univ_succ, Matrix.one_apply]

private lemma scalarPoly (x z : ℂ) (hz : z ≠ 0) :
    (x • 1 - cyclicMatrix A B C z).det = x ^ 3 - 6 * x ^ 2 + 7 * x + 3 - 2 * z - z⁻¹ := by
  rw [← det_submatrix_equiv_self single]
  have h : (x • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℂ) - cyclicMatrix A B C z).submatrix
      single single = x • 1 - !![1, 2, z⁻¹; 1, 2, 1; z, 1, 3] := by
    rw [← scalarMatrix]; ext i j; simp [Matrix.one_apply, single]
  rw [h, det_fin_three]; simp; field_simp; ring

private lemma detProd : (∏ j, (B j).det) = 2 := by norm_num [Fin.prod_univ_succ, B, det_fin_one]

private lemma invertB (j : Fin 3) : IsUnit (B j).det := by
  fin_cases j <;> norm_num [B, det_fin_one]

-- At two boundary twists check both sides as polynomials in the free spectral parameter x.
example (x : ℂ) :
    (x • 1 - cyclicMatrix A B C 1).det = x ^ 3 - 6 * x ^ 2 + 7 * x ∧
    2 * (periodTransfer A B C x - 1).det = -(x ^ 3 - 6 * x ^ 2 + 7 * x) := by
  have e := determinant_duality A B C invertB x 1 one_ne_zero
  rw [detProd, scalarPoly _ _ (by norm_num)] at e
  constructor
  · rw [scalarPoly _ _ (by norm_num)]; ring
  · rw [one_smul] at e; linear_combination - e

example (x : ℂ) :
    (x • 1 - cyclicMatrix A B C 2).det = x ^ 3 - 6 * x ^ 2 + 7 * x - 3 / 2 ∧
    2 * (periodTransfer A B C x - (2 : ℂ) • 1).det = -2 * (x ^ 3 - 6 * x ^ 2 + 7 * x - 3 / 2) := by
  have e := determinant_duality A B C invertB x 2 (by norm_num)
  rw [detProd, scalarPoly _ _ (by norm_num)] at e
  constructor
  · rw [scalarPoly _ _ (by norm_num)]; ring
  · linear_combination - e

-- Noncommuting two-dimensional diagonal blocks: reversing the factor order changes their product.
private abbrev E := Matrix (Fin 2) (Fin 2) ℂ

private abbrev a : Fin 3 → E := ![!![0, 1; 0, 0], !![0, 0; 1, 0], 0]

private abbrev b (_ : Fin 3) : E := 1

private abbrev c (_ : Fin 3) : E := 0

private abbrev blockK : E := !![1, -1; -1, 2]

private lemma blockTransfer : periodTransfer a b c 1 = fromBlocks blockK 0 blockK 0 := by
  simp [periodTransfer, a, b, c, List.ofFn_succ, fromBlocks_multiply]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [blockK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example : (periodTransfer a b c 1 - (2 : ℂ) • 1).det = -4 ∧
    (1 - cyclicMatrix a b c 2).det = -1 := by
  have d : periodTransfer a b c 1 - (2 : ℂ) • 1 =
      fromBlocks (blockK - (2 : ℂ) • 1) 0 blockK ((-2 : ℂ) • 1) := by
    rw [blockTransfer]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have e : (periodTransfer a b c 1 - (2 : ℂ) • 1).det = -4 := by
    rw [d, det_fromBlocks_zero₁₂]; norm_num [det_fin_two, blockK, Matrix.one_apply]
  refine ⟨e, ?_⟩
  have f := determinant_duality a b c (fun _ ↦ by simp [b]) 1 2 (by norm_num)
  rw [e] at f; norm_num [b] at f; linear_combination f / 4

end BlockTransferTest
end
