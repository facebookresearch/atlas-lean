/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningDefs

namespace MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : BoundedStripsPlanningInstance) :
    boundedStripsPlanningDec (bitEncode i) = true ↔
      WellFormed i ∧ BoundedStripsPlanningFeasible i := by
  simp [boundedStripsPlanningDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : BoundedStripsPlanningInstance)
    (h : ¬ WellFormed i) : boundedStripsPlanningDec (bitEncode i) = false := by
  simp [boundedStripsPlanningDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : boundedStripsPlanningDec [true] = false := by
  have h : bitDecode (α := BoundedStripsPlanningInstance) [true] = none := rfl
  simp [boundedStripsPlanningDec, h]

/-- The operator that adds condition `0` reaches the goal `{0}` from the empty state in one
step. -/
example : boundedStripsPlanningDec
    (bitEncode ((1, [([], [], [0], [])], [], ([0], []), [true]) : BoundedStripsPlanningInstance)) =
      true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed SatisfiableConj; decide, [0], by decide, by
    unfold IsGoalState resultSeq; decide⟩

/-- An inapplicable operator leaves the state unchanged: `0` is a precondition and the state
is empty. -/
example : result ∅ ([0], [], [1], []) = ∅ := by decide

/-- An applicable operator adds its add list and then removes its delete list. -/
example : result {0} ([0], [], [1], [0]) = {1} := by decide

/-- With the bound `0` only the empty plan is allowed, and it leaves the goal `{0}` unmet. -/
example : ¬ BoundedStripsPlanningFeasible (1, [([], [], [0], [])], [], ([0], []), []) := by
  rintro ⟨plan, hlen, hgoal⟩
  obtain rfl : plan = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
  simp [IsGoalState, resultSeq] at hgoal

/-- A bound not written in unary is malformed, so the instance is rejected. -/
example : boundedStripsPlanningDec
    (bitEncode ((1, [([], [], [0], [])], [], ([0], []), [false]) : BoundedStripsPlanningInstance)) =
      false :=
  rejects_malformed _ (by unfold WellFormed SatisfiableConj; decide)

end MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning
