/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SingleHitService
import Mathlib.Tactic

open MathlibExt.GameTheory.SingleHitService

example : net 1 1 0=1 / 2 ∧ net 1 0 1=1 := by norm_num [net]
