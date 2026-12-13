/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RiskPoolBreakawayPattern
import Mathlib.Tactic

open MathlibExt.GameTheory.RiskPoolBreakawayPattern

example : risk (fun _ => 4) ({0, 1} : Finset ℕ)=2 := by norm_num [risk]
