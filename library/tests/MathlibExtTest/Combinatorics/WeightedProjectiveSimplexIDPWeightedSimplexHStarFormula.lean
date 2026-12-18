/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
import Mathlib.Tactic.Ring

/-!
# Tests for the weighted simplex $h^*$-formula

Concrete non-reflexive weights exercise the geometric formula in dimensions one and two.
The empty list tests the zero-dimensional boundary.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula

open MetaMathlibExt

example : IsHStarPolynomial (weightedSimplexList [2]) (1 + 2 * Polynomial.X) := by
  have h : hStarFormula [2] = 1 + 2 * Polynomial.X := by
    simp [hStarFormula, weightStatistic, Finset.sum_range_succ]
    ring
  simpa only [h] using weightedSimplex_hStar_formula [2] (by simp)

example : IsHStarPolynomial (weightedSimplexList [2, 2])
    (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2) := by
  have h : hStarFormula [2, 2] = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    simp [hStarFormula, weightStatistic, Finset.sum_range_succ]
    ring
  simpa only [h] using weightedSimplex_hStar_formula [2, 2] (by simp)

example : ¬IsReflexive (weightedSimplexList [2, 2]) := by
  rw [isReflexive_weightedSimplexList_iff _ (by simp)]
  simp

example : IsHStarPolynomial (weightedSimplexList []) 1 := by
  simpa [hStarFormula, weightStatistic] using weightedSimplex_hStar_formula [] (by simp)

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
