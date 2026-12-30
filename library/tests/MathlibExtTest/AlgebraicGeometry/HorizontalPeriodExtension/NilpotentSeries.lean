/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.NilpotentSeries

/-! # Evaluation at zero -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example (f : PowerSeries ℂ) (φ : PowerSeries ℂ →ₐ[ℂ] ℂ) (h : φ PowerSeries.X = 0) :
    φ f = PowerSeries.constantCoeff f := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
    evaluation_sum φ (b := 1) (by simpa using h) f

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
