/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SpatialBreakawayClub
import Mathlib.Tactic

open MathlibExt.GameTheory.SpatialBreakawayClub

example : bill (fun i => (i : ℝ)) 0 4 1 1=6 := by norm_num [bill, Finset.sum_range_succ]
