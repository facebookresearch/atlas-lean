/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformOfferThresholdBudget
import Mathlib.Tactic

-- Offer tickets at the centers of twelve equal slots on both axes. Compare each
-- actual payoff against full-information hindsight, without using the cubic loss.
private def regret (s t u : ℕ) := ((List.range 12).map fun a => ((List.range 12).map fun b =>
  let c := if a<s then t else u
  max a b-(if b<c then a else b)).sum).sum

example : regret 4 0 8=30 ∧ regret 6 3 9=16 ∧ regret 6 0 9=43 := by decide
