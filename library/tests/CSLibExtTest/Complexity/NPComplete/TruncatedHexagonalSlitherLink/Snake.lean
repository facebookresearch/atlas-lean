/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Snake

/-!
# Tests of the board construction
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- With no rows, a cycle exists without any sum tests. -/
example : TruncatedHexagonalSlitherLinkFeasible (board (0, [])) := by
  apply (board_feasible_iff _ (by simp [ExactHittingSet.WellFormed])).mpr
  exact ⟨∅, by simp, by simp⟩

/-- A single selected label hits two intersecting rows. -/
example : TruncatedHexagonalSlitherLinkFeasible (board (3, [[0, 1], [1, 2]])) := by
  apply (board_feasible_iff _ (by unfold ExactHittingSet.WellFormed; decide)).mpr
  exact ⟨{1}, by simp, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
