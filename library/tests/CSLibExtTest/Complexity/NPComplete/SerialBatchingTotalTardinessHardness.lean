/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessHardness
import CSLibExt.Computability.Complexity.Karp.Partition

/-! # Tests for the reduction to serial batching with total tardiness -/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec serialBatchingTotalTardinessDec :=
  satDec_polyManyOneRed_serialBatchingTotalTardiness

-- The empty list needs only the anchors and one setup.
example : SerialBatchingTotalTardinessFeasible (ofPartition []) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
  · intro _ _ h
    exact (lt_irrefl _ h).elim
  · decide +kernel

-- Equal entries can split across nonconsecutive occupied indices. The second finishes at 22.
example : SerialBatchingTotalTardinessFeasible (ofPartition [1, 1]) := by
  refine ⟨fun j => if j.val < 3 then 4 else 7, fun k => if k = 4 then 0 else 11, ?_, ?_⟩
  · unfold IsBatchSchedule
    decide +kernel
  · decide +kernel

-- An odd total cannot be split, even if the schedule uses idle time.
example : ¬SerialBatchingTotalTardinessFeasible (ofPartition [1, 2, 4]) := by
  intro h
  obtain ⟨s, -, hs⟩ := (ofPartition_correct _).mp ⟨Nat.succ_pos _, h⟩
  change s.sum * 2 = 7 at hs
  omega

-- The noncanonical payload [false] denotes two, so the item has duration four.
example : reduce (delimit [false]) =
    bitEncode ((9, [(0, 11), (0, 11), (4, 18)], 2) : SerialBatchingTotalTardinessInstance) := rfl

-- A dangling frame must reject rather than produce the empty yes-instance.
example : serialBatchingTotalTardinessDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
