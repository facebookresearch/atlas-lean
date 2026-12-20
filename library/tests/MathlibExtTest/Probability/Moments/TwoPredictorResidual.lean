/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Moments.TwoPredictorResidual
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory

-- Perfect overlap: dropping either outcome covariance would give the wrong answer.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[fun ω ↦ X ω - (2 * X ω + 3 * X ω); μ] = 16 * Var[X; μ] := by
  rw [variance_two_predictor_residual hX hX hX, covariance_self hX.aemeasurable]
  ring
