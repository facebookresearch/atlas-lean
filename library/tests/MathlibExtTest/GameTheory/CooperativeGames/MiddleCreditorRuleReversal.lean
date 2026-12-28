/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.MiddleCreditorRuleReversal
import Mathlib.Tactic

open MathlibExt.GameTheory.MiddleCreditorRuleReversal

example : level 2 9 8=3 := by norm_num [level]
