/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.UniformLift

/-!
# Uniformly lifting the binary cover and testing the logarithmic estimate
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

open Filter Real

example : ∀ᶠ t : ℕ in atTop,
    Adequate (100 * t) (height (liftStart t) (100 * liftStart t + 1)) := by
  filter_upwards [uniform_lift] with t h
  exact h _ (adequate_initial _)

example : ∀ᶠ x : ℝ in atTop, 44 * log (log x) ^ 2 ≤ log x :=
  tendsto_log_atTop.eventually (scaled_log_pow_le 44 2)
