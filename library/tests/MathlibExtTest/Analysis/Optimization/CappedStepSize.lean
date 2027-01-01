/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.CappedStepSize
import Mathlib.Tactic.NormNum

/-! # Tests for the capped step-size bound -/

open MathlibExt.Analysis.Optimization.CappedStepSize
open MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss

/-- If both coefficients vanish, neither threshold affects the cap. -/
example (a h : ℝ) : step a h 0 0 = h := by simp [step]

/-- The corresponding penalty bound is an equality when one coefficient vanishes. -/
example (a h b c : ℝ) :
    0 * step a h 0 c = Real.sqrt (a * 0) ∧
    0 * step a h b 0 ^ 2 = (a ^ 2 * 0) ^ ((1 : ℝ) / 3) := by simp

/-- A vanishing loss selects the cap. -/
example : step (3 ^ 2) (1 / (2 * 2)) (2 * 2 * 0) 0 = 1 / 4 := by
  rw [step_eq_tunedStep (by norm_num) (by norm_num) (by norm_num)]
  norm_num [tunedStep]

/-- A nonzero linear term alone can select a step below the cap. -/
example : step 1 2 4 0 = 1 / 2 := by
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [step, Real.sqrt_div, h]

/-- The two thresholds can coincide below the cap. -/
example : step 1 2 1 1 = 1 := by norm_num [step]

/-- The step need not minimize the objective on the allowed interval. -/
example : let t := step 1 2 0 1
    t = 1 ∧ 0 < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) ≤ 2 ∧
      1 / (4 / 5 : ℝ) + (4 / 5 : ℝ) ^ 2 < 1 / t + t ^ 2 := by
  norm_num [step]

/-- With neither penalty present the upper bound reduces to the reciprocal term at the cap. -/
example : let t := step 6 2 0 0
    0 < t ∧ t ≤ 2 ∧ 6 / t ≤ 6 / 2 := by
  simpa using balance (a := 6) (h := 2) (b := 0) (c := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
