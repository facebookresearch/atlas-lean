/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReserveBreakawayPrefix
import Mathlib.Tactic

open MathlibExt.GameTheory.ReserveBreakawayPrefix

example : number (fun i : ℕ => (i + 1 : ℕ)) {0, 1}=9 / 5 := by norm_num [number]
