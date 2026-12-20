/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClickomaniaDefs

/-!
# Checks for the CLICKOMANIA definitions
-/

namespace CSLibExtTest.Complexity.NPComplete.ClickomaniaDefs

open MetaMathlibExt.Complexity.NPComplete.Clickomania

-- A full rectangle is well formed; columns of different heights are not.
example : WellFormed [[1, 1], [2, 2]] := by
  unfold WellFormed
  decide

example : ¬ WellFormed [[1], [1, 1]] := by
  unfold WellFormed
  decide

-- One click removes a column of two blocks of one color, leaving the empty board.
example : ClickomaniaFeasible [[1, 1]] := by
  have hadj : SameColorAdj [[1, 1]] (0, 0) (0, 1) := by
    unfold SameColorAdj colorAt
    decide
  have hg0 : InGroup [[1, 1]] (0, 0) (0, 0) := .refl
  have hg1 : InGroup [[1, 1]] (0, 0) (0, 1) := .single hadj
  refine .single ?_
  unfold Move
  refine ⟨(0, 0), by unfold colorAt; rfl, ⟨(0, 1), by decide, hg1⟩, ?_⟩
  unfold click
  simp [List.range_succ, hg0, hg1]

-- Two blocks of different colors form two groups of one block each, so no move is possible.
example : ¬ ClickomaniaFeasible [[1, 2]] := by
  have hno : ∀ b c, ¬ SameColorAdj [[1, 2]] b c := by
    rintro ⟨b1, b2⟩ ⟨c1, c2⟩ h
    unfold SameColorAdj colorAt at h
    rcases b1 with _ | b1 <;> rcases b2 with _ | _ | b2 <;> rcases c1 with _ | c1 <;>
      rcases c2 with _ | _ | c2 <;> simp_all
  have hsolo : ∀ p q, InGroup [[1, 2]] p q → q = p := by
    intro p q h
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hno _ _)
  intro h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨B', hmove, -⟩
  · exact absurd h (by decide)
  · obtain ⟨p, -, ⟨q, hne, hq⟩, -⟩ := hmove
    exact hne (hsolo p q hq)

end CSLibExtTest.Complexity.NPComplete.ClickomaniaDefs
