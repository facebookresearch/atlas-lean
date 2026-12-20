/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RoyaltyRestartSurplus
import Mathlib.Tactic

open MathlibExt.GameTheory.RoyaltyRestartSurplus

example : joint 10 4 3 = 9 := by norm_num [joint]
