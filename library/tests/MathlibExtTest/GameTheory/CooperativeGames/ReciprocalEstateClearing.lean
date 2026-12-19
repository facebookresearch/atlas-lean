/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReciprocalEstateClearing
import Mathlib.Tactic

open MathlibExt.GameTheory.ReciprocalEstateClearing

example : Clears 4 4 1 1 (1 / 2) (1 / 2) 2 2 := by norm_num [Clears]
