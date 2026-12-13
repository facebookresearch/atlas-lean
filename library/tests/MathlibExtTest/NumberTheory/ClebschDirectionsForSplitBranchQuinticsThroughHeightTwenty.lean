/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClebschDirectionsForSplitBranchQuinticsThroughHeightTwenty

import Mathlib

example : (1 : ℤ) ^ 3 + 5 ^ 3 + (-7) ^ 3 + (-8) ^ 3 + 9 ^ 3 = 0 := by
  have h := MetaMathlibExt.clebsch_directions_for_split_branch_quintics_through_height_twenty.1
    1 5 (-7) (-8) 9 (by decide) (by decide)
  exact (h.mpr (Or.inl rfl)).2
