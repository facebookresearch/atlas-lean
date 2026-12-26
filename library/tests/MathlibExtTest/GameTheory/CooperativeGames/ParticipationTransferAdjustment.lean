/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ParticipationTransferAdjustment
import Mathlib.Tactic

open MathlibExt.GameTheory.ParticipationTransferAdjustment

example : history 0 [(1, 3)] 2 2 := by
  convert history.settle (history.initial (s := (0 : ℝ))) (show (1 : ℝ)≤2 by norm_num)
    (show (2 : ℝ)≤3 by norm_num) using 1; norm_num
