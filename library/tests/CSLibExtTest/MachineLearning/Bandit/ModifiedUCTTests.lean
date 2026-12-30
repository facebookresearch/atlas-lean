/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ModifiedUCT
import Mathlib.Tactic.FieldSimp

/-!
# Tests for modified UCT

For $D = 1$ the root has $k_0 = 1 + \sqrt 2$ and $k'_0 = 1$, and the confidence level after one
visit is $\beta_1 = \beta / 12$. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.MachineLearning.Bandit.TreeSearch

namespace CSLibExtTest.MachineLearning.Bandit.ModifiedUCTTests

/-- For `D = 1`, `k₀ = 1 + √2`. -/
example : modifiedUCTCoeff 1 0 = 1 + √2 := by
  have h : √2 ≠ 0 := by positivity
  simp only [modifiedUCTCoeff, Nat.sub_zero, pow_one, add_sub_cancel_left]
  field_simp

/-- For `D = 1`, `k'₀ = 1`. -/
example : modifiedUCTCoeff' 1 0 = 1 := by
  norm_num [modifiedUCTCoeff']

/-- For `D = 1`, `β₁ = β / 12`. -/
example (β : ℝ) : modifiedUCTLevel 1 β 1 = β / 12 := by
  norm_num [modifiedUCTLevel]

end CSLibExtTest.MachineLearning.Bandit.ModifiedUCTTests
