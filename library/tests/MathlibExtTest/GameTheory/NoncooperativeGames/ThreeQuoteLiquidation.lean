/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ThreeQuoteLiquidation
import Mathlib.Tactic

open MathlibExt.GameTheory.ThreeQuoteLiquidation

example : regret (4 / 9) (2 / 3) 1 (1 / 3) (1 / 3)=8 / 27 := by norm_num [regret]
