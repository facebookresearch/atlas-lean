/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.CauchyGreen.Basic

open Complex MeasureTheory MathlibExt.Analysis.Complex.HartogsWanted

-- Recover the translated integral directly from the public transform and its normalization.
example {g : ℂ → ℂ} (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    (∫ t : ℂ, t⁻¹ * barDeriv g (z - t)) = (Real.pi : ℂ) * g z := by
  have h := congrFun (cauchyGreenTransform_barDeriv hgc hg) z
  change (∫ t : ℂ, (Real.pi : ℂ)⁻¹ * t⁻¹ * barDeriv g (z - t)) = g z at h
  simp only [mul_assoc, integral_const_mul] at h
  rw [← h, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
