/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.SecondSettlementLine
import Mathlib.Tactic

open MathlibExt.GameTheory.SecondSettlementLine

example : accepts 2 6 := ⟨2, by norm_num, by norm_num, 0, by norm_num, by norm_num, le_rfl⟩
