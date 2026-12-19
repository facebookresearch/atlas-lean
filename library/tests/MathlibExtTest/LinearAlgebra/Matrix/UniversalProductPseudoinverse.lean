/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UniversalProductPseudoinverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A singular product where reversing uncorrected inverses gives the wrong value -/

open Matrix

namespace ProjectedProductTests

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev A : Mat := !![1, 0; 0, 0]
private abbrev B : Mat := !![2, 0; 1, 0]
private noncomputable abbrev V : Mat := !![2 / 5, 1 / 5; 0, 0]
private noncomputable abbrev X : Mat := !![1 / 2, 0; 0, 0]
private noncomputable abbrev Y : Mat := !![1, 0; 1 / 2, 0]

-- Verify the inverse of each projected factor separately. The input matrices are singular;
-- the full corrected product has (0,0) entry 1/2, while naive reversal gives only 2/5.
example : (A * B).moorePenrose = X ∧ (B.moorePenrose * A.moorePenrose) 0 0 = 2 / 5 ∧
    (A * B).moorePenrose ≠ B.moorePenrose * A.moorePenrose := by
  have a : A.moorePenrose = A := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  have b : B.moorePenrose = V := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [B, V, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  have c : (A.moorePenrose * A * B).moorePenrose = X := by
    rw [a]; symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, B, X, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  have d : (A * B * B.moorePenrose).moorePenrose = Y := by
    rw [b]; symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, B, V, Y, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
  have corrected : (A * B).moorePenrose = X := by
    rw [moorePenrose_mul_eq_projected_reverse, c, d]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  have naive : (B.moorePenrose * A.moorePenrose) 0 0 = 2 / 5 := by
    rw [a, b]; norm_num [A, V, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨corrected, naive, fun h ↦ ?_⟩
  have e := congrArg (fun Z : Mat ↦ Z 0 0) h
  rw [corrected] at e; change X 0 0 = _ at e; rw [naive] at e; norm_num [X] at e

end ProjectedProductTests
