/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExclusiveProjectPivot
import Mathlib.Tactic

open MathlibExt.GameTheory.ExclusiveProjectPivot Finset

example : charge 110 80 100 7 = 0 ∧ charge 110 80 100 35 = 25 := by norm_num [charge]
example : charge 100 80 100 20 = 20 := by norm_num [charge]
example : charge 100 110 170 20 = 90 := by norm_num [charge]

-- When the outside option wins after deletion, the fiscal cost, not the losing group's total,
-- sets the charge. With no other positive valuations this can exactly cover construction.
example : charge 120 80 40 120 = 80 := by norm_num [charge]
