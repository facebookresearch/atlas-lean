/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.HoldupOptionStrike
import Mathlib.Tactic

open MathlibExt.GameTheory.HoldupOptionStrike

example : payoff 8 (1 / 2) 3 4 = payoff 8 (1 / 2) 3 8 := by norm_num [payoff]
