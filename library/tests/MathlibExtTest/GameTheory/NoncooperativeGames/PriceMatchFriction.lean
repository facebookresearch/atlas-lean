/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PriceMatchFriction
import Mathlib.Tactic

open MathlibExt.GameTheory.PriceMatchFriction

example : cash 1 2 3 5=6 ∧ cash 1 1 3 5=3 := by norm_num [cash]
