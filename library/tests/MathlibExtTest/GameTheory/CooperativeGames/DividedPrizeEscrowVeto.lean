/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.DividedPrizeEscrowVeto
import Mathlib.Tactic

open MathlibExt.GameTheory.DividedPrizeEscrowVeto

example : response 2 1 (1 / 2) (1 / 3) := by norm_num [response, Set.mem_Icc]
