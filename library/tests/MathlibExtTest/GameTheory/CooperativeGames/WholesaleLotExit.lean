/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.WholesaleLotExit
import Mathlib.Tactic

open MathlibExt.GameTheory.WholesaleLotExit

example : ((4 : ℝ) * 2 / 3)<3 := by norm_num
