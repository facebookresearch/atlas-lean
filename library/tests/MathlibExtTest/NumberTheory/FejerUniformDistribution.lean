/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FejerUniformDistribution

open Filter Topology Finset

-- A non-square-root example: one quarter of the two-thirds powers lie in this interval modulo one.
example : Tendsto (fun N : ℕ ↦ ((range N).filter (fun n : ℕ ↦
    1 / 4 ≤ Int.fract ((n : ℝ) ^ (2 / 3 : ℝ)) ∧
      Int.fract ((n : ℝ) ^ (2 / 3 : ℝ)) < 1 / 2)).card / (N : ℝ)) atTop (𝓝 (1 / 4)) := by
  convert Real.uniform_distribution_rpow (σ := 2 / 3) (by norm_num) (by norm_num)
    (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) using 2
  norm_num
