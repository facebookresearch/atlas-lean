/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Counters

/-!
# Tests of the incidence counters
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- A shared label may occur in several columns, even with a very large universe. -/
example : Counters (2 ^ 40, [[3], [3, 7]]) := by
  apply (counters_iff_feasible _ (by unfold ExactHittingSet.WellFormed; decide)).mpr
  exact ⟨{3}, by simp, by simp⟩

/-- The dummy column must not make an empty row feasible. -/
example : ¬Counters (0, [[]]) := by
  rw [counters_iff_feasible _ (by unfold ExactHittingSet.WellFormed; decide)]
  rintro ⟨_, _, h⟩
  exact Nat.zero_ne_one (h [] (by simp))

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
