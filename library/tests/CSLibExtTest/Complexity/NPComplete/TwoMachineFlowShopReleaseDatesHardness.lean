/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesHardness

/-! # Tests of the reduction from SAT to `F2|r_j|C_max` -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

open BitstringEncoding Partition

-- Doubled items `[2, 0, 2]` with target `2`: the separator `(1, 2)` released at `2`, item jobs
-- `(2, 0)`, `(0, 0)`, `(2, 0)` released at `0`, deadline `5`.
example : inst 2 [2, 0, 2] =
    ((2, [[1, 2], [2, 0], [0, 0], [2, 0]], 5), [2, 0, 0, 0]) := rfl

-- The writer on the SUBSET SUM encoding of the doubled PARTITION instance `[1, 0, 1]`.
example : writer (reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode (inst 2 [2, 0, 2]) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The empty instance has only the separator, of lengths `1` and `0`, and deadline `1`.
example : writer (reduceToSubsetSum (bitEncode ([] : List ℕ))) =
    bitEncode (((2, [[1, 0]], 1), [0]) : TwoMachineFlowShopReleaseDatesInstance) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The reduction from PARTITION on a balanced, an odd and an undecodable input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    twoMachineFlowShopReleaseDatesDec (f (bitEncode ([1, 2, 3] : List ℕ))) = true ∧
    twoMachineFlowShopReleaseDatesDec (f (bitEncode ([1] : List ℕ))) = false ∧
    twoMachineFlowShopReleaseDatesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    exact (partitionDec_bitEncode [1, 2, 3]).mpr ⟨[3], (List.Sublist.refl [3]).cons 2 |>.cons 1,
      rfl⟩
  · rw [← h, Bool.eq_false_iff]
    intro hx
    obtain ⟨s, -, hs⟩ := (partitionDec_bitEncode [1]).mp hx
    simp only [List.sum_cons, List.sum_nil] at hs
    omega
  · rw [← h]
    have bad : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, bad]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
