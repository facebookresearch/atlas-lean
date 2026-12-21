/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedRuleLevelOne
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (h : 3/4 ≤ |𝔼 x, f x|) :=
  biased_rule_level_one f sg ⟨1/4, by constructor <;> norm_num⟩ (by norm_num; exact h)
