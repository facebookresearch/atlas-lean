/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SwitchingBarrierLocation
import Mathlib.Tactic

open MathlibExt.GameTheory.SwitchingBarrierLocation

example : quote 0 (2 / 3) (1 / 3)=4 / 9 := by norm_num [quote]
