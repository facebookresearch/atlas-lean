/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauStaircase

open Complex MetaMathlibExt

-- A height shorter than the translation does not require a separate case.
example {f : ℂ → ℂ} {b : ℕ → ℝ} (h : Differentiable ℂ f) (hs : Summable b)
    (hb : ∀ j : ℕ, ∀ z : ℂ, -j - 1 ≤ z.re → z.re ≤ -j → ‖f z‖ ≤ b j) :
    ‖∫ t : ℝ in 0..1, f (t * I)‖ ≤ 202 * ∑' j, b j := by
  simpa using norm_integral_le_of_summable_left_strips (A := 0) zero_le_one
    (fun z _ _ ↦ h z) hs (fun j z hl hr _ _ ↦ hb j z (by simpa using hl) (by simpa using hr))
