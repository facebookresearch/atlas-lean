/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Forcing

/-!
# Tests of propagation from the zero strip
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- An empty row cannot reach its required output. -/
example : ¬TruncatedHexagonalSlitherLinkFeasible (board (0, [[]])) := by
  intro h
  obtain ⟨_, _, H⟩ := (fits_circuit_iff (0, [[]])
    (by unfold ExactHittingSet.WellFormed; decide)).mp (fits_of_feasible _ h)
  exact Nat.zero_ne_one (H [] (by simp))

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
