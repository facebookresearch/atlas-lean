/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GreedyMonotoneRestriction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open BooleanCube

example (f : BoolCube 10 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) (h : Monotone f)
    (bias : -(1/2:ℝ) ≤ 𝔼 x,f x) :=
  greedy_monotone_restriction (k := 1) (t := 107) (by decide) (by norm_num) f sg h (1/2)
    (by constructor <;> norm_num) bias (by norm_num)
