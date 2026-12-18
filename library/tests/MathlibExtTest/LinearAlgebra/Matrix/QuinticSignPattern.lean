/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.QuinticSignPattern
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the characteristic polynomials of the signed five-by-five pattern -/

open Matrix Polynomial

namespace QuinticSignPatternTest

private def Realized (a b c d e : ℝ) : Prop :=
  ∃ u : Fin 11 → ℝ, (∀ i, 0 < u i) ∧ (cfvQuinticMatrix u).charpoly =
    X ^ 5 + C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e

-- Two arbitrary free coefficients cannot overcome the obstruction.
example (b d e : ℝ) (he : e ≠ 0) : ¬ Realized 0 b 0 d e := by
  intro h
  have := (exists_charpoly_cfvQuinticMatrix_iff 0 b 0 d e).mp h
  simp [he] at this

-- Restore either of the two missing coefficients, or let the constant vanish.
example (b d : ℝ) : Realized (-1) b 0 d 1 :=
  (exists_charpoly_cfvQuinticMatrix_iff ..).mpr (Or.inl (by norm_num))

example (b d : ℝ) : Realized 0 b (-1) d 1 :=
  (exists_charpoly_cfvQuinticMatrix_iff ..).mpr (Or.inr (Or.inl (by norm_num)))

example (b d : ℝ) : Realized 0 b 0 d 0 :=
  (exists_charpoly_cfvQuinticMatrix_iff ..).mpr (Or.inr (Or.inr rfl))

-- An independent evaluation for a realization whose superdiagonal is not normalized.
private def weights : Fin 11 → ℝ := ![1, 2, 1, 3, 1, 2, 5, 1, 2, 1, 4]

private def shifted : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, -2, 0, 0, -1; 0, 2, -3, 0, -1; 0, 0, 2, -2, 0;
    0, 0, -5, 2, -1; 2, 1, 0, 0, 6]

example : (cfvQuinticMatrix weights).charpoly.eval 2 = -96 := by
  rw [Matrix.eval_charpoly]
  have hs : Matrix.scalar (Fin 5) (2 : ℝ) - cfvQuinticMatrix weights = shifted := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cfvQuinticMatrix, weights, shifted, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hs, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
    submatrix_apply]
  norm_num [shifted, Fin.succAbove, Fin.reduceFinMk]

end QuinticSignPatternTest
