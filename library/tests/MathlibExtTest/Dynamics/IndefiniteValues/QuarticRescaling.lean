/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.QuarticRescaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Scaling a mixed quartic -/

namespace MathlibExt.Dynamics.IndefiniteValues

example : dilate ![1, -2, 0, 3] 2 = ![16, -16, 0, 6] := by
  funext i
  fin_cases i <;> norm_num [dilate]

example : drift ![4, -1, 1, 2] 2 = 20 := by norm_num [drift]

example : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ b : ℝ, 0 ≤ σ * b → ∃ s, drift ![0,0,-1,0] s = b := by
  apply drift_ray
  intro h
  simpa using congrFun h 2

end MathlibExt.Dynamics.IndefiniteValues
