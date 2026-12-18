/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LogDistribution

open Filter Topology Finset

-- Some interval fails the uniform-frequency test, with indexing starting at log 1.
example : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ¬Tendsto (fun N : ℕ ↦
    ((range N).filter (fun n ↦ a ≤ Int.fract (Real.log (n + 1 : ℕ)) ∧
      Int.fract (Real.log (n + 1 : ℕ)) < b)).card / (N : ℝ)) atTop (𝓝 (b - a)) := by
  by_contra! h
  exact Real.log_nat_not_uniformly_distributed h
