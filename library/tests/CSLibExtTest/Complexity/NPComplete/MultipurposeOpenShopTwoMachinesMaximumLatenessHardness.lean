/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessHardness

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open BitstringEncoding

-- Empty PARTITION data produces one zero-duration job eligible on either machine.
example : reduce [] = bitEncode (([[0, 1]], [[0]], [0], 0, 0) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) := by decide

-- Equal durations at different positions can go on different machines.
example : multipurposeOpenShopTwoMachinesMaximumLatenessDec (reduce (bitEncode ([2, 2] : List ℕ))) =
    true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[2], (List.Sublist.refl [2]).cons 2, rfl⟩

-- An odd total admits no equal split, even with a zero entry.
example : multipurposeOpenShopTwoMachinesMaximumLatenessDec (reduce (bitEncode ([0, 3] : List ℕ))) =
    false := by
  rw [← reduce_correct, Bool.eq_false_iff]
  intro h
  obtain ⟨s, -, hs⟩ := (Partition.partitionDec_bitEncode _).mp h
  simp only [List.sum_cons, List.sum_nil] at hs
  omega

-- An unterminated frame is not the empty PARTITION list.
example : multipurposeOpenShopTwoMachinesMaximumLatenessDec (reduce [true]) = false := rfl

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
