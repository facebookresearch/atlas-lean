/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticSchemeStability
import Domains.Biology.Dynamics.RatioDependentPredatorPrey
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the diagonal stochastic predator-prey stencils -/

open Biology.RatioDependentPredatorPrey MeasureTheory ProbabilityTheory
open WantedExt.Biology.RatioDependentPredatorPreyWanted
open scoped Real

-- The diagonal drift coefficients agree with the single-species rates after
-- removing the quadratic prey loss.
example (a b c d f m P Q : ℝ) :
    preyRate a b c m P 0 + b * P ^ 2 = a * P ∧ predatorRate d f m 0 Q = -d * Q := by
  simp [preyRate, predatorRate]
  ring

-- The explicit alternating mode reaches the boundary at D = 1/2 for zero drift.
example : sfeFactor 0 0 (1 / 2) 1 π 0 = -1 := by
  norm_num [sfeFactor, Real.sin_pi_div_two]

-- Predator mortality is implicit. The old predator value is not lost.
example : nsfdFactor 0 2 0 1 1 0 0 = 3 / 5 := by
  norm_num [nsfdFactor]

-- At positive growth the noise-only bound already fails at unit step and D = 1/2.
example : (∫ z, nsfdFactor 1 0 1 (1 / 2) 1 0 z ^ 2 ∂gaussianReal 0 1) = 5 / 2 := by
  have h := (meanSquareStability 1 0 1 (1 / 2) 1 1 0 le_rfl (by norm_num)
    zero_lt_one le_rfl).2.1
  norm_num at h
  exact h

-- No mesh condition is needed for the nonstandard estimate.
example (θ : ℝ) : (∫ z, nsfdFactor 1 0 2 100 1 θ z ^ 2 ∂gaussianReal 0 1) ≤ 8 := by
  have h := (meanSquareStability 1 0 2 100 1 1 θ le_rfl (by norm_num)
    zero_lt_one le_rfl).2.2.1
  norm_num at h
  exact h
