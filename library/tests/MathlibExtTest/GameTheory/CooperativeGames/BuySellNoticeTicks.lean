/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BuySellNoticeTicks
import Mathlib.Tactic

open MathlibExt.GameTheory.BuySellNoticeTicks

example : receipt (1 / 3) 3 11 2 3=5 ∧ receipt (1 / 3) 3 11 3 3=3 := by norm_num [receipt]
