/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RescueCapDefault
import Mathlib.Tactic

open MathlibExt.GameTheory.RescueCapDefault

example : net 1 0>net 1 3 ∧ net 3 1>net 3 0 := by norm_num [net]
