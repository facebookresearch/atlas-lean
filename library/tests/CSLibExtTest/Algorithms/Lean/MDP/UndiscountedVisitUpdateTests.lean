/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.UndiscountedVisitUpdate

/-!
# Tests for the policy-gradient update without discount weights

For `γ = 1/2` at `θ = 0`, where `σ(0) = 1/2` and `σ'(0) = 1/4`:

* the value from the first state is `γ σ(0)² = 1/8`;
* the Jacobian of the update without discount weights has off-diagonal entries `1/16` (second
  coordinate, along `θ₀`) and `1/32` (first coordinate, along `θ₁`), which differ: the update is not
  a gradient.
-/

open Real

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.UndiscountedVisitUpdate

private theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

-- The value from the first state at `θ = 0`.
example : stochValue twoDecisionMDP (1 / 2) twoDecisionMDP_stochastic half_nonneg' half_lt_one'
    (logisticPolicy 0) 0 = 1 / 8 := by
  rw [stochValue_logistic]
  simp [sigmoid_zero]
  norm_num

-- The derivative of the second coordinate along `θ₀` at `0` is `σ'(0)² = 1/16`.
example : HasDerivAt (fun x ↦ weightedUpdate half_nonneg' half_lt_one' 1 ![x, 0] 1)
    (1 / 16) 0 := by
  simp only [weightedUpdate_eq]
  have h := (((hasDerivAt_sigmoid 0).mul_const (sigmoid 0 * (1 - sigmoid 0))).const_mul 1)
  convert h using 1
  · funext x
    simp
  · simp [sigmoid_zero]
    norm_num

-- The derivative of the first coordinate along `θ₁` at `0` is `γ σ'(0)² = 1/32`.
example : HasDerivAt (fun x ↦ weightedUpdate half_nonneg' half_lt_one' 1 ![0, x] 0)
    (1 / 32) 0 := by
  simp only [weightedUpdate_eq]
  have h := (hasDerivAt_sigmoid 0).const_mul (1 / 2 * (sigmoid 0 * (1 - sigmoid 0)))
  convert h using 1
  · funext x
    simp
  · simp [sigmoid_zero]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.UndiscountedVisitUpdate
