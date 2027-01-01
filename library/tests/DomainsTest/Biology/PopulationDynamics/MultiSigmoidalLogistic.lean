/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MultiSigmoidalLogistic

open Domains.Biology.PopulationDynamics.MultiSigmoidalLogistic Real Set Filter Topology Polynomial
open MathlibExt.Probability.InhomogeneousLinearBirthDeath

-- The curve takes its initial size at the initial time.
example : curve 1 (C 2 * X) 3 0 0 = 3 := curve_self zero_le_one 3 0

-- For `Q = X²`, `η = 1` and initial size `1` at time `0`, the curve tends to `2`.
example : Tendsto (curve 1 (X ^ 2) 1 0) atTop (𝓝 2) := by
  convert tendsto_curve_atTop (η := 1) (Q := X ^ 2) one_pos (by simp)
    (by simp) 1 0 using 2
  norm_num

-- For `Q = 2X` the curve solves the logistic equation with rate `2`.
example (t : ℝ) :
    HasDerivAt (curve 1 (C 2 * X) 3 0)
      (2 * curve 1 (C 2 * X) 3 0 t *
        (1 - curve 1 (C 2 * X) 3 0 t / (3 * (1 + exp (-(2 * 0))) / 1))) t :=
  hasDerivAt_curve_linear one_pos 2 3 0 t

-- Birth rate `h + 1` and death rate `1`, from two individuals: the mean is the curve.
example (t : ℝ) (ht : 0 ≤ t) :
    ∑' n : ℕ, n * transitionProb (fun u ↦ rate 1 (C 2 * X) u + 1) (fun _ ↦ 1) 0 t 2 n =
      curve 1 (C 2 * X) 2 0 t := by
  have hc := continuous_rate (η := 1) (Q := C 2 * X) zero_le_one
  have hpos (u : ℝ) (_ : 0 ≤ u) : 0 ≤ rate 1 (C 2 * X) u + 1 := by
    have : 0 ≤ rate 1 (C 2 * X) u := by
      rw [rate_def]
      simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one, eval_C,
        eval_mul, eval_X]
      positivity
    linarith
  have h := (mean_eq_curve_iff_of_continuousOn (η := 1) (Q := C 2 * X)
    (birth := fun u ↦ rate 1 (C 2 * X) u + 1) (death := fun _ ↦ 1) zero_le_one
    (n₀ := 2) two_ne_zero (hc.add continuous_const).continuousOn continuousOn_const hpos).mpr
    (fun u _ ↦ by simp) t ht
  simpa using h
