/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.QuadraticBacktracking

/-! # Regression tests for the clipped quadratic trial -/

open MathlibExt.Analysis.Optimization.QuadraticBacktracking

-- The first trial fails, and the interpolating quadratic proposes its actual minimum.
example :
    let F : ℝ → ℝ := fun t => (t - 1 / 4) ^ 2
    ¬ Accepts F (-1 / 2) (1 / 4) (trial F (-1 / 2) 0) ∧
      trial F (-1 / 2) 1 = 1 / 4 ∧ Accepts F (-1 / 2) (1 / 4) (trial F (-1 / 2) 1) := by
  norm_num [Accepts, trial, nextTrial, max_def, min_def]

-- A steep parabola's proposed step is clipped to the lower safeguard.
example : nextTrial (fun t : ℝ => 50 * t ^ 2 - t) (-1) 1 = 1 / 10 := by
  norm_num [nextTrial, max_def, min_def]

-- A failed trial can also be clipped by the upper safeguard.
example : nextTrial (fun t : ℝ => 4 / 5 * t ^ 2 - t) (-1) 1 = 1 / 2 := by
  norm_num [nextTrial, max_def, min_def]
