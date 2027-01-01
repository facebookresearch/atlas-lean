/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    twoProcessorNoWaitFlowShopOneTaskJobsDec :=
  satDec_polyManyOneRed_twoProcessorNoWaitFlowShopOneTaskJobs

-- Repeated weights are distinct jobs, and zeros do not require extra start times.
example : partitionToShop (bitEncode ([1, 0, 1] : List ℕ)) =
    bitEncode (([(true, 5, 1), (true, 5, 1), (false, 0, 4), (false, 0, 4)], 11) :
      TwoProcessorNoWaitFlowShopOneTaskJobsInstance) := by
  rw [partitionToShop, bitDecode_bitEncode]
  rfl

-- Even when every weight is zero the two separating jobs fit.
example : twoProcessorNoWaitFlowShopOneTaskJobsDec
    (partitionToShop (bitEncode ([0, 0, 0] : List ℕ))) = true := by
  rw [← partitionToShop_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], List.nil_sublist _, rfl⟩

-- The extra tick in the first window cannot make an odd total splittable.
example : twoProcessorNoWaitFlowShopOneTaskJobsDec
    (partitionToShop (bitEncode ([1, 2] : List ℕ))) = false := by
  rw [← partitionToShop_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, -, hs⟩
  change s.sum * 2 = 3 at hs
  omega

-- A noncanonical natural payload is decoded, not treated as a framing error.
example : partitionToShop (delimit [false]) = partitionToShop (bitEncode ([2] : List ℕ)) := by
  have h : bitDecode (α := List ℕ) (delimit [false]) = some [2] := rfl
  simp only [partitionToShop, h, bitDecode_bitEncode]

-- A truncated frame is not the empty list, which would be a yes-instance.
example : partitionToShop [true] = [] := rfl

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
