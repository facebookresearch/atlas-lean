/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RectangularSecurity
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open Matrix Convexity
open MathlibExt.GameTheory.RectangularSecurity MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.RectangularSecurity

private noncomputable def row : StdSimplex ℝ (Fin 3) :=
  .ofWeights ![5 / 14, 9 / 14, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])
private noncomputable def col : StdSimplex ℝ (Fin 4) :=
  .ofWeights ![9 / 14, 5 / 14, 0, 0] (by intro j; fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_four])

-- The mixture on the first two columns is optimal for the second table, not the first.
example : IsMinimaxStrategy (table true) col ∧ ¬ IsMinimaxStrategy (table false) col := by
  constructor
  · exact ((optimal_profiles true row col).2.2).mpr (by intro j; simp [col])
  · intro h; have bad := ((optimal_profiles false row col).2.2).mp h 1
    norm_num [col] at bad

-- In the unshifted second game, unused rows/columns are genuinely slack.
example : (table true *ᵥ col.weights) 2 = 19 / 7 ∧
    (row.weights ᵥ* table true) 2 = 59 / 14 ∧ (row.weights ᵥ* table true) 3 = 34 / 7 := by
  norm_num [table, row, col, mulVec, vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]

private noncomputable def adjusted (r s t : ℝ) := Matrix.of fun (i : Fin 3) (j : Fin 4) =>
  table true i j + (if i = 2 then r else 0) + (if j = 2 then s else if j = 3 then t else 0)
private def valid (r s t : ℝ) := matrixGameValue (adjusted r s t) = 45 / 14 ∧
  IsMaximinStrategy (adjusted r s t) row ∧ IsMinimaxStrategy (adjusted r s t) col

-- All three thresholds can bind together. Passing any one invalidates the original certificate.
example : valid (1 / 2) (-1) (-(23 / 14)) ∧ ¬valid (3 / 5) 0 0 ∧
    ¬valid 0 (-(11 / 10)) 0 ∧ ¬valid 0 0 (-2) := by
  have h (r s t : ℝ) : valid r s t ↔ r ≤ 1 / 2 ∧ -1 ≤ s ∧ -(23 / 14) ≤ t :=
    offset_certificate r s t row col (by intro i; simp [row]) (by intro j; simp [col])
  norm_num [h]

end MathlibExtTest.RectangularSecurity
