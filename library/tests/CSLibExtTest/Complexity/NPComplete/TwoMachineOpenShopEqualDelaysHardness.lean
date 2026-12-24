/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysHardness

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

open BitstringEncoding Partition
open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance)

-- A zero total gives zero delay, but the zero-length jobs are still present.
example : reframeShop (reduceToSubsetSum (bitEncode ([0, 0] : List ℕ))) =
    bitEncode ((0, 0, [(0, 0, 0), (0, 0, 0)], 0) : TwoMachineFlowShopTwoDelayValuesInstance) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, reframeShop_spec]
  rfl

-- Preserve repeated occurrences and the common delay.
example : reframeShop (reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode ((2, 2, [(2, 0, 2), (0, 0, 2), (2, 0, 2)], 4) :
      TwoMachineFlowShopTwoDelayValuesInstance) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, reframeShop_spec]
  rfl

-- An odd total must not be rounded down to obtain the window length.
example : reframeShop (reduceToSubsetSum (bitEncode ([1] : List ℕ))) =
    bitEncode ((1, 1, [(2, 0, 1)], 2) : TwoMachineFlowShopTwoDelayValuesInstance) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, reframeShop_spec]
  rfl

-- The empty PARTITION instance and a truncated frame require opposite answers.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    twoMachineOpenShopEqualDelaysDec (f []) = true ∧
    twoMachineOpenShopEqualDelaysDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_twoMachineOpenShopEqualDelays
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h]
    exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩
  · rw [← h]
    have bad : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, bad]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
