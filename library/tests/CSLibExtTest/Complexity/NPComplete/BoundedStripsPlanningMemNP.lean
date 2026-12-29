/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningMemNP

/-!
# BOUNDED STRIPS PLANNING NP membership tests

The tests decide an instance solved by two operators, the second of which needs the first and
deletes what the first adds, the same instance with the bound `1`, and an undecodable bit string,
and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedStripsPlanningMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

-- Two conditions; `o₀` adds `1`, and `o₁` needs `1`, adds `0` and deletes `1`. The goal asks for
-- `0` and forbids `1`.
private def ops : List Operator := [([], [], [1], []), ([1], [], [0], [1])]

-- The bound `2` admits the plan `(o₀, o₁)`.
private def twoSteps : BoundedStripsPlanningInstance := (2, ops, [], ([0], [1]), [true, true])

-- The bound `1` admits no plan: `o₀` alone leaves `0` unmet and `o₁` alone does not apply.
private def oneStep : BoundedStripsPlanningInstance := (2, ops, [], ([0], [1]), [true])

private theorem twoSteps_accepted : boundedStripsPlanningDec (bitEncode twoSteps) = true := by
  classical
  simp only [boundedStripsPlanningDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold twoSteps ops WellFormed SatisfiableConj; decide,
    [⟨0, by decide⟩, ⟨1, by decide⟩], by decide, ?_⟩
  unfold IsGoalState resultSeq
  decide

private theorem oneStep_rejected : boundedStripsPlanningDec (bitEncode oneStep) = false := by
  classical
  simp only [boundedStripsPlanningDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨plan, hlen, hgoal⟩
  change plan.length ≤ 1 at hlen
  match plan, hlen with
  | [], _ => revert hgoal; unfold IsGoalState resultSeq; decide
  | [a], _ =>
    have h : ∀ o ∈ ops, ¬ IsGoalState ([0], [1]) (result ([] : List ℕ).toFinset o) := by
      unfold ops IsGoalState; decide
    exact h _ (List.getElem_mem a.isLt) hgoal

example : boundedStripsPlanningDec [true] = false := by
  have h : bitDecode (α := BoundedStripsPlanningInstance) [true] = none := rfl
  simp [boundedStripsPlanningDec, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoSteps).length ∧
      R (bitEncode twoSteps, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneStep).length →
      R (bitEncode oneStep, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := boundedStripsPlanning_mem_NP
  refine ⟨p, R, hR, (h _).mp twoSteps_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode oneStep, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneStep_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.BoundedStripsPlanningMemNP
