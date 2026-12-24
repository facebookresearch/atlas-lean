/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CommonRoyaltyBackstop
import Mathlib.Tactic

open MathlibExt.GameTheory.CommonRoyaltyBackstop

example : joins 1 (1 / 2) 0 0 (1 / 2) 0 := by intro s _; norm_num
