/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CashBargainPhysicalOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.CashBargainPhysicalOrder

example : score 4 4 2=8 := by norm_num [score]
