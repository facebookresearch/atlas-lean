/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.SpikeSlab
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests of spike-and-slab odds and of the singular part of a mixture -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

-- With equal prior odds, residual zero, slab variance three and noise variance one,
-- the likelihood ratio favors the spike two to one.
example : SpikeSlab.inclusion (1 / 2) 3 1 0 = 1 / 3 := by
  rw [SpikeSlab.inclusion_eq_inv_one_add_odds (by norm_num) (by norm_num) _ _ one_ne_zero]
  norm_num

-- A zero prior spike weight stays zero even with nonzero residual.
example (z : ℝ) : SpikeSlab.inclusion 1 2 1 z = 1 := by
  rw [SpikeSlab.inclusion_eq_inv_one_add_odds zero_lt_one le_rfl _ _ one_ne_zero]
  simp

-- Coincident atom and slab point masses still form a probability measure.
example {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : ℝ) :
    SpikeSlab.mixture p s (Measure.dirac s) Set.univ = 1 := by
  let _ := SpikeSlab.isProbabilityMeasure_mixture s (Measure.dirac s) hp hp'
  exact measure_univ
