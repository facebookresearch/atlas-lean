/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.GroupLossCarryforward
import Mathlib.Tactic

open MathlibExt.GameTheory.GroupLossCarryforward

example : assessed (fun t => if t=1 then 5 else -2) 2 = 5 := by norm_num [assessed]
