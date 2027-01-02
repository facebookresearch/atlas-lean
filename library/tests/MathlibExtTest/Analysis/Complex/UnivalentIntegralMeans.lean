/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentIntegralMeans
import Mathlib.Tactic.NormNum

open Metric Real
open MathlibExt.Analysis.UnivalentClassSShared

example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun z => ‖deriv f z‖ ^ (1 / 144 : ℝ)) 0 r ≤ (1 - r) ^ (-(1 / 1296 : ℝ)) := by
  simpa only [show 16 * (1 / 144 : ℝ) ^ 2 = 1 / 1296 by norm_num] using
    Complex.circleAverage_deriv_rpow_le hf (s := 1 / 144) (by norm_num) hr hr1

open MeasureTheory in
example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ z in closedBall (0 : ℂ) r, (1 - ‖z‖) ^ (-(575 / 576 : ℝ)) * ‖deriv f z‖ ^ (1 / 144 : ℝ) ≤
      2 * π * (1 / (1 - (575 / 576 + 16 * (1 / 144) ^ 2))) :=
  Complex.integral_weighted_deriv_rpow_le hf (by norm_num) (by norm_num) hr hr1
