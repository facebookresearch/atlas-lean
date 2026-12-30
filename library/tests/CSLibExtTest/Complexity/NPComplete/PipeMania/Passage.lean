/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Passage

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

/-- The last return to the source is an artificial step, not an immediate reversal. -/
example : PipeManiaFeasible ([[false, false]], (0, 0, 1), 1) := by
  let v := fun x : Bool => (0, x.toNat)
  refine feasible_of_cycle _ Bool.not v false ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_
  · exact Function.Involutive.bijective Bool.not_not
  · intro P h x y
    cases x <;> cases y
    · rfl
    · exact (h false).symm
    · exact h false
    · rfl
  · intro x h
    cases x
    · exact (h rfl).elim
    · unfold IsFree source cols rows v; decide
  · unfold Toward source outlet v; decide
  · intro x h
    cases x
    · exact ⟨1, by decide, by unfold Toward v; decide⟩
    · exact (h rfl).elim
  · intro x h h'
    cases x
    · exact (h' rfl).elim
    · exact (h rfl).elim
  · intro x y h e
    cases x <;> cases y <;> simp_all [v]

end MetaMathlibExt.Complexity.NPComplete.PipeMania
