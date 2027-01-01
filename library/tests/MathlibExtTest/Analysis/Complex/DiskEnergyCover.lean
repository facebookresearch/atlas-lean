/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskEnergyCover
import Mathlib.Tactic.NormNum

open Metric MeasureTheory Real

example {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (h0 : F 0 = 1) :
    π * r ^ 2 ≤ ∫ z in closedBall (0 : ℂ) r, ‖F z‖ ^ 2 := by
  simpa [h0] using Complex.disk_integral_norm_sq_lower hf hr (closedBall_subset_ball hr')
