/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsHardness

/-! # Tests of the reduction from SAT to `1|s-batch|Σw_jU_j` -/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open BitstringEncoding Partition

-- Doubled items `[2, 0, 2]` with target `2`: jobs `(4, 4)`, `(0, 0)`, `(4, 4)`, due dates `5`,
-- bound `4`.
example : inst 2 [2, 0, 2] = ((1, [(4, 4), (0, 0), (4, 4)], 4), [5, 5, 5]) := rfl

-- The writer on the SUBSET SUM encoding of the doubled PARTITION instance `[1, 0, 1]`.
example : writer (reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode (inst 2 [2, 0, 2]) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The empty instance has the setup job structure only.
example : writer (reduceToSubsetSum (bitEncode ([] : List ℕ))) =
    bitEncode (((1, [], 0), []) : SerialBatchingWeightedLateJobsInstance) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The reduction from PARTITION on a balanced, an odd and an undecodable input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    serialBatchingWeightedLateJobsDec (f (bitEncode ([1, 2, 3] : List ℕ))) = true ∧
    serialBatchingWeightedLateJobsDec (f (bitEncode ([1] : List ℕ))) = false ∧
    serialBatchingWeightedLateJobsDec (f [true]) = false := by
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

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
