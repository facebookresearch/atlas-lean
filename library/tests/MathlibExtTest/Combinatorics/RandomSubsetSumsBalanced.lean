/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomSubsetSumsBalanced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for balanced random subset sums

The empty subset represents zero once but does not represent the nonzero element of a two-element
group. In contrast, the singleton containing that nonzero element represents both elements once.
-/

open Finset MathlibExt.Combinatorics.RandomSubsetSumsBalancedErdosProblem1179Wanted

example : subsetSumCount (∅ : Finset (ZMod 2)) 0 = 1 := by
  classical
  simp [subsetSumCount, filter_singleton]

example : subsetSumCount (∅ : Finset (ZMod 2)) 1 = 0 := by
  classical
  simp [subsetSumCount, filter_singleton]

example : subsetSumCount ({1} : Finset (ZMod 2)) 1 = 1 := by
  have h : ({1} : Finset (ZMod 2)).powerset = {∅, {1}} := by decide
  classical
  simp [subsetSumCount, h, filter_insert, filter_singleton]

example : balancedSubsetSumsThresholdLogTwo := balancedSubsetSumsThresholdLogTwo_holds
