/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanUnitMultiPurposeJobShopMakespanMemNP

/-!
# Tests for `unitMultiPurposeJobShopMakespan_mem_NP`

The membership theorem is restated, and a concrete instance with two jobs on three machines is
checked to be well formed and to have a schedule of makespan `2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan.Test

/-- The decision problem lies in NP. -/
example : unitMultiPurposeJobShopMakespanDec ∈ Cslib.Complexity.NP :=
  unitMultiPurposeJobShopMakespan_mem_NP

/-- Two jobs of two operations each, every operation eligible on machines `1` and `2`, and the
bound `K = 2`. -/
private abbrev inst : UnitMultiPurposeJobShopInstance :=
  (3, [[[1, 2], [1, 2]], [[1, 2], [2, 1]]], 2)

/-- The instance is well formed. -/
example : WellFormed inst := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

/-- Job `j` runs on machine `j + 1`, its operation `k` starting at time `k`. -/
example : UnitMultiPurposeJobShopMakespanFeasible inst := by
  refine ⟨fun t => t.1.val + 1, fun t => t.2.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · decide
  · decide
  · intro j k k' h
    dsimp only
    omega
  · intro j k h
    revert j k
    decide

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan.Test
