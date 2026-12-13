/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.TwoLevelBestShotRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoLevelBestShotRegret

example : payoff (1 / 2) (1 / 4) (3 / 4) (1 / 2)=1 / 2 := by norm_num [payoff]
