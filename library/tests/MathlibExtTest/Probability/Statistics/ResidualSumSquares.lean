/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ResidualSumSquares
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum

namespace MathlibExt.Probability.Statistics.Tests

open Causality

private def observations (i : Fin 4) : ℝ := i.val

-- The intervals skip index 2. The means are 1/2 and 3, so the correction is 25/6.
example : residualSumSquares observations ({0, 1} ∪ {3} : Finset (Fin 4)) = 14 / 3 := by
  have hi : Set.OrdConnected (↑({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [show ({0, 1} : Finset (Fin 4)) = Finset.Icc 0 1 by decide, Finset.coe_Icc]
    exact Set.ordConnected_Icc
  have hj : Set.OrdConnected (↑({3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [Finset.coe_singleton]
    exact Set.ordConnected_singleton
  rw [residualSumSquares_union_of_intervals observations _ _ hi hj
    (by decide) (by decide) (by decide)]
  norm_num [residualSumSquares, sampleMean, observations, Finset.sum_insert]

-- A noninterval set and a singleton with equal means have zero correction.
example : residualSumSquares observations ({0, 2} ∪ {1} : Finset (Fin 4)) = 2 := by
  rw [residualSumSquares_union_of_disjoint observations {0, 2} {1}
    (by decide) (by decide) (by decide)]
  norm_num [residualSumSquares, sampleMean, observations, Finset.sum_insert]

-- A singleton has zero residual sum, even with the divide-by-size variance convention.
example : residualSumSquares observations {3} = 0 := by
  rw [residualSumSquares_eq_card_mul_sampleVar observations {3} (by decide)]
  simp [FiniteProbability.sampleVar, FiniteProbability.sampleMean_eq_sum_div]

end MathlibExt.Probability.Statistics.Tests
