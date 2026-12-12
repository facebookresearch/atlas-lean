/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SingleRewardInspection
import Mathlib.Tactic

open MathlibExt.GameTheory.SingleRewardInspection

namespace MathlibExtTest.GameTheory.SingleRewardInspection

-- An interior saddle with unequal reward and penalty. The two possible legal-action
-- histories call for different probabilities, not just one correct root marginal.
example : ∃ P : Plan 4, P.1.val = 5 / 18 ∧ P.2.1.1.val = 1 / 5 ∧ P.2.2.1.val = 4 / 13 ∧
    ∀ Y, -(7 / 6 : ℝ) ≤ payoff 2 7 4 2 P Y := by
  obtain ⟨P, _, hP, hl, _⟩ := security_with_inspection_probability
    (b := 2) (r := 7) (by norm_num) (by norm_num) 4 2
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hP.1]; norm_num [inspectProb, denom, Finset.sum_range_succ, Nat.choose]
  · rw [hP.2.1.1]; norm_num [inspectProb, denom, Finset.sum_range_succ, Nat.choose]
  · rw [hP.2.2.1]; norm_num [inspectProb, denom, Finset.sum_range_succ, Nat.choose]
  · intro Y; convert hl Y using 1
    norm_num [value, denom, Finset.sum_range_succ, Nat.choose]

private def lastMove (p : unitInterval) : Plan 1 := ⟨p, (), ()⟩
private def respond : Plan 2 := ⟨0, lastMove 1, lastMove 0⟩
private noncomputable def firstMix : Plan 2 := ⟨⟨1 / 4, by norm_num, by norm_num⟩, lastMove 1, lastMove 1⟩

-- Wait legally in the first period, then violate only if the inspection was spent.
example : payoff 2 7 2 1 firstMix respond = -(7 / 4 : ℝ) := by
  norm_num [firstMix, respond, lastMove, payoff]

-- Identical intended actions catch the violation with a budget and miss it without one.
example : payoff 2 7 1 1 (lastMove 1) (lastMove 1) = 14 ∧
    payoff 2 7 1 0 (lastMove 1) (lastMove 1) = -7 := by norm_num [payoff, lastMove]

-- The horizon, coverage, budget, and zero-penalty boundaries all use the same model.
example : value 0 7 0 0 = 0 ∧ value 0 7 2 4 = 0 ∧ value 0 7 4 0 = -7 ∧
    inspectProb 0 4 2 = 1 / 2 := by
  norm_num [value, inspectProb, denom, Finset.sum_range_succ, Nat.choose]

-- At zero reward off-equilibrium play does not matter either.
example (b : ℝ) (n m : ℕ) (P Q : Plan n) : payoff b 0 n m P Q = 0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [payoff, ih]

#print axioms MathlibExt.GameTheory.SingleRewardInspection.security_with_inspection_probability
#print axioms MathlibExt.GameTheory.SingleRewardInspection.saddle_value

end MathlibExtTest.GameTheory.SingleRewardInspection
