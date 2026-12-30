/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.FallbackPurchaseTrap
import Mathlib.Tactic

open MathlibExt.GameTheory.FallbackPurchaseTrap

example : payoff (3 / 4) (4 / 5) (4 / 5)=1 / 5 := by norm_num [payoff]
