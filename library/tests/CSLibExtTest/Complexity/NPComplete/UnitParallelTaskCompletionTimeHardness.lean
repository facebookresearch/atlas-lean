/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeHardness
import CSLibExt.Computability.Complexity.Karp.PartitionReductions

/-! # Tests for the reduction to unit-time parallel tasks -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    unitParallelTaskCompletionTimeDec := satDec_polyManyOneRed_unitParallelTaskCompletionTime

-- Zero weights, including the padding, become positive jobs even when the total is zero.
example : scheduleBits (bitEncode ([0, 0] : List ℕ)) =
    bitEncode ((2, [1, 1, 1, 1], 6) : UnitParallelTaskInstance) := by
  rw [scheduleBits_encode]
  rfl

-- Repeated entries remain separate jobs. The batches [6, 6, 5] and [7, 5, 5] both fill 17.
example : scheduleBits (bitEncode ([1, 1, 2] : List ℕ)) =
    bitEncode ((17, [6, 6, 7, 5, 5, 5], 9) : UnitParallelTaskInstance) := by
  rw [scheduleBits_encode]
  rfl

-- Missing the SUBSET-SUM target gives the odd singleton [1]. Rounding down leaves the
-- first job too large, so the resulting instance rejects even before scheduling.
example : unitParallelTaskCompletionTimeDec (scheduleBits (Partition.reduceFromSubsetSum [])) =
    false := by
  rw [show Partition.reduceFromSubsetSum [] = bitEncode ([1] : List ℕ) from rfl,
    scheduleBits_encode]
  have h : ¬ WellFormed (2, [3, 2], 3) := by unfold WellFormed; decide
  change unitParallelTaskCompletionTimeDec
    (bitEncode ((2, [3, 2], 3) : UnitParallelTaskInstance)) = false
  simp [unitParallelTaskCompletionTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime
