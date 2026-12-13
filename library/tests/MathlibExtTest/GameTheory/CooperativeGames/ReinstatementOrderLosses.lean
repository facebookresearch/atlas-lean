/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReinstatementOrderLosses
import Mathlib.Tactic

open MathlibExt.GameTheory.ReinstatementOrderLosses

example : paid 10 (1 / 2) 4 9=12 ∧ paid 10 (1 / 2) 9 4=13 := by norm_num [paid]
