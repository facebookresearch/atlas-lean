/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.OddPowerSine

example (x : ℝ) : Real.oddPowerSine 3 x 0 = x * Real.sin x := by
  simp [Real.oddPowerSine]

example (x : ℝ) : Real.oddPowerSine 3 x 2 = x * Real.sin (x ^ 5) := rfl

example : Real.oddPowerSine 2 0 = 0 := by
  ext i
  simp [Real.oddPowerSine]

-- A single parameter approximates both target coordinates.
example : ∃ x, dist (![2, -3] : Fin 2 → ℝ) (Real.oddPowerSine 2 x) < 1 / 100 :=
  Metric.denseRange_iff.mp (Real.denseRange_oddPowerSine 2 (by decide)) _ _ (by norm_num)
