/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.CenteredCorrelation
import Mathlib.Probability.Moments.Covariance

open MeasureTheory ProbabilityTheory MathlibExt.Dynamics.Ergodic.Mixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} (hT : MeasurePreserving T μ μ) (f g : Lp ℝ 2 μ)

-- The pullback of the first class gives the pointwise formula under the integral.
example (n : ℕ) : centeredCorrelation hT n f g =
    (∫ x, f (T^[n] x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  apply congrArg (· - (∫ x, f x ∂μ) * (∫ x, g x ∂μ))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hT.iterate n)] with x hx
  exact congrArg (· * g x) hx

-- At lag zero this is covariance, with no normalization by standard deviations.
example : centeredCorrelation hT 0 f g = cov[f, g; μ] := by
  simpa only [centeredCorrelation, Function.iterate_zero, Lp.compMeasurePreserving_id_apply,
    Pi.mul_apply] using (covariance_eq_sub (Lp.memLp f) (Lp.memLp g)).symm
