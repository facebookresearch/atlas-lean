/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PromotionSwapCost
import Mathlib.Tactic

open MathlibExt.GameTheory.PromotionSwapCost

-- The only three ballots all put the first opponent nearer the target.
example : ¬Feasible 0 0 3 0 0 1 := by rw [crossing]; decide
example : Feasible 0 0 3 0 2 2 := by rw [crossing]; decide
