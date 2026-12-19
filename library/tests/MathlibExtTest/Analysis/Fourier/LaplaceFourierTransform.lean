/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.LaplaceFourierTransform

open Complex Real

-- At `u = 0` the transform is the total integral `∫ e^{-|x|} = 2`.
example : ∫ x : ℝ, Complex.exp ((0 : ℝ) * x * I) * Real.exp (-|x|) = 2 := by
  rw [LaplaceFourierTransform.integral_exp_mul_exp_neg_abs]; norm_num

-- At `u = 1` the transform is `1`.
example : ∫ x : ℝ, Complex.exp ((1 : ℝ) * x * I) * Real.exp (-|x|) = 1 := by
  rw [LaplaceFourierTransform.integral_exp_mul_exp_neg_abs]; norm_num

-- The Poisson kernel `P(·, 1)` has total integral `1` (take `u = 0`).
example : ∫ x : ℝ, Complex.exp ((0 : ℝ) * x * I) * ((1 / (π * (x ^ 2 + 1 ^ 2)) : ℝ) : ℂ) = 1 := by
  rw [LaplaceFourierTransform.integral_exp_mul_poissonKernel one_pos]; simp

-- At frequency `u = -2` and height `y = 3` the transform is `e^{-6}`.
example : ∫ x : ℝ, Complex.exp ((-2 : ℝ) * x * I) * ((3 / (π * (x ^ 2 + 3 ^ 2)) : ℝ) : ℂ) =
    Real.exp (-6) := by
  rw [LaplaceFourierTransform.integral_exp_mul_poissonKernel (by norm_num)]; norm_num
