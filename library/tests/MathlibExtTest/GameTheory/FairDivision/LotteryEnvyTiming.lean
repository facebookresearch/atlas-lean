/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.LotteryEnvyTiming
import Mathlib.Tactic

open MathlibExt.GameTheory.LotteryEnvyTiming

example : price 4 4 = 4 ∧ max (price 4 (-2)) (price (-2) 4) = 1 := by norm_num [price]
