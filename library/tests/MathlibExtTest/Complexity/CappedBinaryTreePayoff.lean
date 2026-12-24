/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CappedBinaryTreePayoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example : IsLeast {c : ℝ | ∃ s : ℝ, |s|≤1 ∧ 0≤c-s ∧ 6≤c+s} 5 := by
  have h := (capped_binary_tree_payoff (.mul (.of 0) (.of 6)) (fun _ => 1)
    (fun _ => zero_le_one) []).1
  change IsLeast {c : ℝ | ∃ s : ℝ, |s|≤1 ∧ 0≤c-s ∧ 6≤c+s}
    (max ((0+6)/2) (max 0 6-1)) at h
  convert h using 1; norm_num
