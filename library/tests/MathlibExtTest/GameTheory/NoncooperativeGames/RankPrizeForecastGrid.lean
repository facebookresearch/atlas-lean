/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RankPrizeForecastGrid
import Mathlib.Tactic

open MathlibExt.GameTheory.RankPrizeForecastGrid

example : pay (3 / 4) (1 / 8) 1 (fun _ => 1 / 2) 0=3 / 16 := by norm_num [pay]
