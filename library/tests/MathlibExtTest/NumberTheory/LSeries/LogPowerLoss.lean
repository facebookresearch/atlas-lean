/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.LogPowerLoss

open MetaMathlibExt Filter

-- The endpoint η = 1 needs no slack in the final exponential.
example (K : ℝ) : ∀ᶠ T : ℝ in atTop,
    Real.exp (K * Real.log (T ^ (21 : ℝ)) ^ (1 / 2 : ℝ)) * Real.log (1 + T ^ (20 : ℝ)) ≤
      21 * Real.exp (2 * Real.log T / Real.log (Real.log T)) := by
  filter_upwards [Perron.eventually_log_mul_exp_le (θ := 1 / 2) (r := 21) (q := 20)
    (η := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl K] with T h
  simpa only [mul_one, show (20 : ℝ) + 1 = 21 by norm_num] using h.2
