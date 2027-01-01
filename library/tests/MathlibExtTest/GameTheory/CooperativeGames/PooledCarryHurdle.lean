/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PooledCarryHurdle
import Mathlib.Tactic

open MathlibExt.GameTheory.PooledCarryHurdle

example : carry 2 (1 / 2) 3=1 ∧ carry 2 (1 / 2) 6=3 := by norm_num [carry]
