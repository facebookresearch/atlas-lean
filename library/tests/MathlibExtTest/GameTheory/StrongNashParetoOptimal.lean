/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StrongNashParetoOptimal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for strong Nash equilibria being Pareto optimal

* With one player, a strong Nash equilibrium minimizes the player's cost.
* In the prisoner's dilemma, mutual defection is a pure Nash equilibrium, but both players pay
  less if both cooperate, so it is not a strong Nash equilibrium.
-/

open MathlibExt.GameTheory

namespace MathlibExtTest.GameTheory.StrongNashParetoOptimal

-- With one player, a strong Nash equilibrium minimizes the player's cost.
example {S : Unit → Type*} (c : Unit → (∀ i, S i) → ℝ) (s : ∀ i, S i)
    (h : IsStrongNashEquilibrium c s) (s' : ∀ i, S i) : c () s ≤ c () s' := by
  by_contra hlt
  exact h.isPureNash_and_paretoOptimal.2 ⟨s', fun _ => (lt_of_not_ge hlt).le, (), lt_of_not_ge hlt⟩

-- The prisoner's dilemma: `true` is defection. Each player pays `1` if both cooperate, `2` if
-- both defect, and `0` or `3` if it alone defects or cooperates.
def dilemma (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if s i then (if s (i + 1) then 2 else 0) else (if s (i + 1) then 3 else 1)

-- Mutual defection is a pure Nash equilibrium.
example : PotentialGame.IsPureNash dilemma fun _ => true := by
  intro i a
  fin_cases i <;> cases a <;> norm_num [dilemma, Function.update]

-- Both players pay less if both cooperate, so mutual defection is not a strong Nash equilibrium.
example : ¬IsStrongNashEquilibrium dilemma fun _ => true := by
  intro h
  refine h.isPureNash_and_paretoOptimal.2 ⟨fun _ => false, fun i => ?_, 0, ?_⟩ <;>
    norm_num [dilemma]

end MathlibExtTest.GameTheory.StrongNashParetoOptimal
