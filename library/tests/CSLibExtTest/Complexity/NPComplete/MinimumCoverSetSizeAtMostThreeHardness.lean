/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MINIMUM COVER with sets of size at most three
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- The same polynomial-time map preserves a satisfiable formula, a contradiction and a
truncated input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumCoverSetSizeAtMostThreeDec (f (encodeCNF [[(0, true)]])) = true ∧
    minimumCoverSetSizeAtMostThreeDec (f (encodeCNF [[]])) = false ∧
    minimumCoverSetSizeAtMostThreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumCoverSetSizeAtMostThree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

/-- The empty exact cover still gets a positive budget. -/
example : WellFormed (toCover (0, [])) ∧ SetCover.SetCoverFeasible (toCover (0, [])) := by
  exact ⟨by unfold WellFormed SetCover.WellFormed; decide, [], by decide, by decide, by decide⟩

/-- Equal triples in different positions need only be used once. -/
example : SetCover.SetCoverFeasible (toCover (2, [[0, 1, 2], [0, 1, 2], [3, 4, 5]])) := by
  exact ⟨[[0, 1, 2], [3, 4, 5]], by decide, by decide, by decide⟩

/-- All six elements occur, but every pair of triples overlaps. -/
example : ¬ SetCover.SetCoverFeasible (toCover (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])) := by
  simp only [SetCover.SetCoverFeasible, ← List.mem_sublists]
  decide

/-- Even an unused set must have three distinct elements in range. -/
example : ¬ WellFormed (toCover (1, [[0, 1, 2], [0, 1]])) ∧
    ¬ WellFormed (toCover (1, [[0, 1, 2], [0, 1, 1]])) ∧
    ¬ WellFormed (toCover (1, [[0, 1, 2], [0, 1, 3]])) := by
  unfold WellFormed SetCover.WellFormed
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree
