/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallestDenominatorLimitLaw

/-!
# Boundary cases for smallest-denominator windows

For Farey order one the endpoints are zero and one. At width one the uncovered set is a
singleton, not empty: the approximation window excludes its endpoints.
-/

open MetaMathlibExt MeasureTheory

private theorem zero_one_neighbor : Farey.IsFareyNeighbor 1 0 1 := by
  apply Farey.det_one_and_sum_gt_imp_neighbor <;> norm_num

example : {x ∈ Set.Icc (0 : ℝ) 1 | 1 < smallestDenominator x 1} = {1 / 2} := by
  have H := setOf_smallestDenominator_gt_of_fareyNeighbor zero_one_neighbor (δ := 1) zero_lt_one
  norm_num at H ⊢
  exact H

example : (volume {x ∈ Set.Icc (0 : ℝ) 1 | 1 < smallestDenominator x (1 / 4)}).toReal =
    3 / 4 := by
  simpa using volume_smallestDenominator_gt_of_fareyNeighbor zero_one_neighbor
    (δ := 1 / 4) (by norm_num) |>.trans (by norm_num)

example : ∫ s, logSmallestDenominatorDensity s = 1 := integral_logSmallestDenominatorDensity

-- The interval has length one half, so the limit is one half of the full density tail.
example (L : ℝ) : Filter.Tendsto (fun δ => (volume {x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) |
    L - Real.log δ / 2 < Real.log (smallestDenominator x δ)}).toReal) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((1 / 2) * ∫ s in Set.Ioi L, logSmallestDenominatorDensity s)) := by
  have H := (tendsto_volume_log_smallestDenominator_gt (1 / 4) (3 / 4) L
    (by norm_num) (by norm_num) (by norm_num)).2.2
  norm_num at H ⊢
  exact H
