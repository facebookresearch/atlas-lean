/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.OneUseMatchBoost
import Mathlib.Tactic

open MathlibExt.GameTheory.OneUseMatchBoost

example : win (1 / 2) (2 / 3) (1 / 3)=1 / 2 := by norm_num [win]
