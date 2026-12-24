/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesHardness

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

open BitstringEncoding Partition
open TwoMachineFlowShopReleaseDates (TwoMachineFlowShopReleaseDatesInstance)

-- The two occurrences go in different windows. Neither the zero nor its release date is lost.
example : reduce (bitEncode ([1, 0, 1] : List ℕ)) =
    bitEncode (((2, [[2, 2], [0, 4], [2, 0], [0, 0], [2, 0]], 6), [2, 0, 0, 0, 0]) :
      TwoMachineFlowShopReleaseDatesInstance) := by
  rw [reduce, bitDecode_bitEncode]
  rfl

example : TwoMachineOpenShopReleaseDatesFeasible
    ((2, [[2, 2], [0, 4], [2, 0], [0, 0], [2, 0]], 6), [2, 0, 0, 0, 0]) := by
  apply schedule (xs := [2, 0, 2]) (b := 2) rfl
  exact ⟨[2], by decide, rfl⟩

-- With a zero deadline even the two extra jobs have zero duration.
example : twoMachineOpenShopReleaseDatesDec (reduce []) = true := by
  rw [← reduce_correct]
  exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩

-- An odd total cannot be split, even though the output decodes.
example : twoMachineOpenShopReleaseDatesDec (reduce (bitEncode ([1] : List ℕ))) = false := by
  rw [← reduce_correct, Bool.eq_false_iff]
  intro yes
  obtain ⟨s, -, h⟩ := (partitionDec_bitEncode [1]).mp yes
  change s.sum * 2 = 1 at h
  omega

-- A false-ended payload decodes to 2. A truncated frame does not decode at all.
example : reduce [true, false, false] = bitEncode (shop [4] 2) := rfl
example : reduce [true] = [] := rfl

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec twoMachineOpenShopReleaseDatesDec :=
  satDec_polyManyOneRed_twoMachineOpenShopReleaseDates

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
