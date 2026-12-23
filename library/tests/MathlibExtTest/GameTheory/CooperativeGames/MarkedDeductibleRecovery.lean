/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.MarkedDeductibleRecovery
import Mathlib.Tactic

open MathlibExt.GameTheory.MarkedDeductibleRecovery

example : charge 2 [1, 3] 2=5 / 4 ∧ charge 2 [2, 2] 2=3 / 2 := by norm_num [charge]
