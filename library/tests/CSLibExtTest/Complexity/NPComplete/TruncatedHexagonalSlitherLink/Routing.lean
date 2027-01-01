/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Routing

/-!
# Coverage of the horizontal runs
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- A cycle with all possible detours still reaches the last row. -/
example (a : ExactHittingSet.ExactHittingSetInstance) :
    ∃ w : (route a (fun _ _ => 1)).Walk (east 6 4) (east 6 4),
      w.IsCycle ∧ east 6 (span a + 3) ∈ w.support := by
  obtain ⟨w, hw, h⟩ := covering_cycle a (fun _ _ => 1)
  have hs : 16 ≤ span a := by unfold span; omega
  exact ⟨w, hw, h _ _ le_rfl (by omega) (by omega) le_rfl⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
