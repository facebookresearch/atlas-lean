/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.ThetaTransformStrip

open Filter Chebyshev

-- The bound must extend to the left of the imaginary axis at full contour height.
example : ∀ᶠ u : ℝ in atTop,
    ‖normalizedThetaErrorContinuation (↑(-(1 / u)) + ↑(u ^ 12) * Complex.I)‖ ≤ u ^ 2 := by
  filter_upwards [MetaMathlibExt.ThetaEstimate.transform_strip, eventually_ge_atTop 1]
    with u hu h
  refine (hu _ ?_ ?_).2 <;>
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 1 / u), abs_of_nonneg (by positivity : 0 ≤ u ^ 12)] <;>
    linarith [show 0 ≤ 1 / u by positivity]
