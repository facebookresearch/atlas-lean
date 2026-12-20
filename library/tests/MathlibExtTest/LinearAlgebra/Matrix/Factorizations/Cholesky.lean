/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix

/-- A nondiagonal positive definite two-by-two matrix has the indicated unique upper factor. -/
example (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.IsUpperTriangular)
    (hRd : ∀ i, 0 < R i i) (hRA : Rᵀ * R = !![4, 2; 2, 10]) :
    R = !![2, 1; 0, 3] := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]
  have hT : T.IsUpperTriangular := by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> norm_num [T] at *
  have hd (i : Fin 2) : 0 < T i i := by
    fin_cases i <;> norm_num [T]
  have hTA : Tᵀ * T = !![4, 2; 2, 10] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hA : (!![(4 : ℝ), 2; 2, 10]).PosDef :=
    hTA ▸ posDef_transpose_mul_of_isUpperTriangular hT (fun i => (hd i).ne')
  exact ((cholesky_factorization _).1 hA).unique ⟨hR, hRd, hRA⟩ ⟨hT, hd, hTA⟩

/-- The converse accepts nonzero negative diagonal entries. -/
example : ((diagonal (fun _ : Fin 1 => (-2 : ℝ)))ᵀ * diagonal (fun _ => -2)).PosDef := by
  apply (cholesky_factorization (0 : Matrix (Fin 1) (Fin 1) ℝ)).2
  · exact blockTriangular_diagonal _
  · intro i
    norm_num

/-- The theorem includes the zero-dimensional positive definite case. -/
example : ∃! R : Matrix (Fin 0) (Fin 0) ℝ,
    R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = 1 :=
  (cholesky_factorization 1).1 Matrix.PosDef.one
