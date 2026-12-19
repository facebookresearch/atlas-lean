/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtSevenNewtonAndFrozenSlopeErrors

open MetaMathlibExt

example : ∃ r : ℚ_[3], r ^ 2 = 7 ∧ ‖r - 1‖ < 1 ∧
    ‖(fun a : ℚ_[3] ↦ a - (a ^ 2 - 7) / (2 * a))^[3] 1 - r‖ = (1 / 3 : ℝ) ^ 8 := by
  obtain ⟨r,R,L,H⟩ := sqrt_seven_newton_and_frozen_slope_errors
  exact ⟨r,R,L,(H 3).1⟩
