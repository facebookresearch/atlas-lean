/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FirstOrderTransitionProbability
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Filter MeasureTheory Real WantedExt.Physics
open scoped Topology

-- At resonance the peak grows quadratically in time.
example : firstOrderTransitionKernel 2 0 = 4 := by
  calc
    firstOrderTransitionKernel 2 0 = (2 : ℝ) ^ 2 :=
      (firstOrderTransitionProbability_longTime.1 2 (by norm_num)).2.1
    _ = 4 := by norm_num

-- At unit time and detuning π the sine numerator is one.
example : firstOrderTransitionKernel 1 π = (2 / π) ^ 2 := by
  rw [(firstOrderTransitionProbability_longTime.1 1 zero_lt_one).2.2.1 π pi_ne_zero]
  simp [sin_pi_div_two, div_pow]

-- A Gaussian centered at one probes the translated kernel with a nonzero limiting value.
example : Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ,
    exp (-((ω - 1) ^ 2)) * firstOrderTransitionKernel t (ω - 1)) atTop (𝓝 (2 * π)) := by
  have hg : Integrable (fun ω : ℝ => exp (-((ω - 1) ^ 2))) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).comp_sub_right 1
  simpa using firstOrderTransitionProbability_longTime.2 _ 1 hg (by fun_prop)
