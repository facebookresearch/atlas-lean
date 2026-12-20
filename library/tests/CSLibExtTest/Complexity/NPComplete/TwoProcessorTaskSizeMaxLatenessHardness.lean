/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLatenessHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSum

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness

open BitstringEncoding Cslib.Complexity.Karp

-- A truncated input becomes a single job longer than the lateness bound.
example : reduce [true] = bitEncode (([(2, 1, 0)], 1, 0) :
    TwoProcessorTaskSizeMaxLatenessInstance) := reframe_eq [2] 1

-- Empty input data with target zero gives two zero-duration tasks, not an empty schedule.
example : reduce (encodeSS [] 0) = bitEncode (([(0, 1, 0), (0, 1, 0)], 0, 0) :
    TwoProcessorTaskSizeMaxLatenessInstance) := reframe_eq [0, 0] 0

-- Equal entries can be assigned to different processors.
example : twoProcessorTaskSizeMaxLatenessDec (reduce (encodeSS [1, 1] 1)) = true := by
  rw [← reduce_correct, subsetSumDec_encodeSS_eq_true]
  exact ⟨[1], (List.Sublist.refl [1]).cons 1, rfl⟩

-- An odd total cannot be split even when one duration vanishes.
example : twoProcessorTaskSizeMaxLatenessDec
    (bitEncode (([(0, 1, 0), (6, 1, 0)], 3, 0) : TwoProcessorTaskSizeMaxLatenessInstance)) =
      false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨s, -, hs⟩ := (schedule_doubled [0, 3] (by decide)).mp h
  simp only [List.sum_cons, List.sum_nil] at hs
  omega

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness
