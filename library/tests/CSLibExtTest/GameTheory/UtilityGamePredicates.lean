/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.UtilityGamePredicates
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory Cslib.GameTheory

namespace CSLibExtTest.UtilityGamePredicates

-- Only `false` is available; the game has a single player and a single profile.
private def actions (_ : Unit) : Finset Bool := {false}

private def game : StrategicGame Unit (fun i => {a : Bool // a ∈ actions i}) where
  payoff _ _ := 1
  strategy_nonempty _ := ⟨false, by simp [actions]⟩

-- Constant social value one covers the unit payoff, while the marginal is zero.
example : (utilityGamePredicates actions game (fun _ => 1)).IsValid := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fun _ => ?_, fun _ _ => ?_⟩
  · simp [game, UtilityGame.profileValue]
  · simp [game, UtilityGame.marginalValue, UtilityGame.profileValue]

example : ¬ (utilityGamePredicates actions game (fun _ => 1)).IsBasic := by
  intro h
  let s : (UtilityGame.mk actions game (fun _ => 1)).Profile := fun _ => ⟨false, by simp [actions]⟩
  have heq := h.2 s ()
  norm_num [game, UtilityGame.marginalValue, UtilityGame.profileValue] at heq

-- An unavailable element still matters for monotonicity on the *whole* ground set.
example : ¬ (utilityGamePredicates actions game (fun X => if true ∈ X then 0 else 1)).IsMonotone := by
  intro h
  have hle := h (Finset.empty_subset ({true} : Finset Bool))
  norm_num at hle

end CSLibExtTest.UtilityGamePredicates
