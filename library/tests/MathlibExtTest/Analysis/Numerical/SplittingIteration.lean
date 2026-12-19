/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.SplittingIteration
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix

private noncomputable def coeff : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 3, 4]
private noncomputable def rhs : Fin 2 → ℝ := ![5, 6]
private noncomputable def start : Fin 2 → ℝ := ![1, 2]

private lemma coeff_diag_ne_zero (i : Fin 2) : coeff i i ≠ 0 := by
  fin_cases i <;> norm_num [coeff]

-- Both methods give 3/2 in the first row. Jacobi uses the old first component
-- in the second row and gives 3/4; Gauss–Seidel uses 3/2 instead and gives 3/8.
example : coeff.jacobiStep rhs start = ![3 / 2, 3 / 4] := by
  unfold jacobiStep
  apply (splittingStep_eq_iff_mulVec_eq (isUnit_det_jacobiPreconditioner coeff_diag_ne_zero)).2
  funext i
  fin_cases i <;>
    norm_num [coeff, rhs, start, mulVec_diagonal, sub_mulVec, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diag_apply]

example : coeff.gaussSeidelStep rhs start = ![3 / 2, 3 / 8] := by
  unfold gaussSeidelStep
  apply (splittingStep_eq_iff_mulVec_eq (isUnit_det_gaussSeidelPreconditioner coeff_diag_ne_zero)).2
  funext i
  fin_cases i <;>
    norm_num [gaussSeidelPreconditioner, strictLowerPart, coeff, rhs, start, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diag_apply]

example : coeff.sorStep 1 rhs start = coeff.gaussSeidelStep rhs start :=
  sorStep_one coeff rhs start

-- With ω = 2 the old and updated components both contribute to the sweep.
example : coeff.sorStep 2 rhs start = ![2, -2] := by
  unfold sorStep
  apply (splittingStep_eq_iff_mulVec_eq
    (isUnit_det_sorPreconditioner coeff_diag_ne_zero (by norm_num))).2
  funext i
  fin_cases i <;>
    norm_num [sorPreconditioner, strictLowerPart, coeff, rhs, start, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diag_apply]

end Matrix
