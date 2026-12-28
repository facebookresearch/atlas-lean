/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SharedRouteBreakawaySubsidy
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedRouteBreakawaySubsidy

example : invoice 2 (fun i => if i=0 then 0 else if i=1 then 1 else 5) 3=5 := by
  norm_num [invoice]
