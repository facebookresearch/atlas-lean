/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.OddReflectionSemicircleMeans
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for semicircle means of an odd reflection

The imaginary part, whose odd reflection is itself: the lower semicircle integral on the unit
circle is `-2` and the mean is `0`. The square of the imaginary part, which is not harmonic, still
gives the cancellation.
-/

open Complex Real

-- For `u = Im` on the unit circle about `0`, the lower semicircle integral is `-∫₀^π sin = -2`.
example : ∫ θ in (-π)..0, oddReflection (fun z => z.im) ((0 : ℝ) + (1 : ℝ) * exp (θ * I)) = -2 := by
  rw [integral_oddReflection_lower_eq_neg _ 0 one_pos]
  simp only [ofReal_zero, zero_add, ofReal_one, one_mul, exp_ofReal_mul_I_im, integral_sin,
    Real.cos_pi, Real.cos_zero]
  norm_num

-- For `u = Im`, continuous with `u(0) = 0`, the angular mean on the unit circle about `0` is `0`.
example :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, oddReflection (fun z => z.im) ((0 : ℝ) + (1 : ℝ) * exp (θ * I))
      = 0 ∧ oddReflection (fun z => z.im) ((0 : ℝ) : ℂ) = 0 :=
  circleMean_oddReflection_eq_zero one_pos continuous_im.continuousOn (by simp)

-- The cancellation needs no harmonicity: `u = Im²` on the circle of radius `2` about `1`.
example : ∫ θ in (-π)..0, oddReflection (fun z => z.im ^ 2) ((1 : ℝ) + (2 : ℝ) * exp (θ * I)) =
    -∫ θ in (0 : ℝ)..π, ((1 : ℝ) + (2 : ℝ) * exp (θ * I) : ℂ).im ^ 2 :=
  integral_oddReflection_lower_eq_neg _ 1 two_pos
