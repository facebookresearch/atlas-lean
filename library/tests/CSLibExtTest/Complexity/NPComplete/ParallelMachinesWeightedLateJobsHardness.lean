/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsHardness

/-! # Tests of the reduction from PARTITION to `Pm||Σw_iU_i` -/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open BitstringEncoding Partition
open Computability (encodeNat)

-- A zero item still becomes a job of positive length, every due date and the bound are
-- `D = 4 * 2 - 1`, and the added job has processing time `D` and weight `2 * D + 1`.
example : inst 2 4 1 [2, 0] = ((([9, 1, 7], [(1, 1), (1, 1)], 7), [7, 7, 7]), [9, 1, 15]) := rfl

-- With one machine there is no added job.
example : inst 1 4 1 [2, 0] = ((([9, 1], [(1, 1)], 7), [7, 7]), [9, 1]) := rfl

-- The bit writers give `2 ^ 3 * 3 + 1`, `2 ^ 3 * 0 + 1` and `2 ^ 8 * (5 + 1) - 1`.
example : itemBits [false, false] (encodeNat 3) = encodeNat 25 := by decide +kernel
example : itemBits [false, false] (encodeNat 0) = encodeNat 1 := by decide +kernel
example : dueBits (delimit (encodeNat 5)) = encodeNat 1535 := by decide +kernel

-- The whole map on a small input: doubled items `[2, 0]`, target `1`, three machines.
example : writer 3 (reduceToSubsetSum (bitEncode ([1, 0] : List ℕ))) =
    bitEncode (inst 3 (2 ^ ((Cslib.Complexity.Karp.encodeSS [2, 0] 1).length + 1)) 1 [2, 0]) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The empty PARTITION instance, a balanced pair, an odd total and a truncated frame.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    parallelMachinesWeightedLateJobsDec 2 (f []) = true ∧
    parallelMachinesWeightedLateJobsDec 2 (f (bitEncode ([1, 1] : List ℕ))) = true ∧
    parallelMachinesWeightedLateJobsDec 2 (f (bitEncode ([1] : List ℕ))) = false ∧
    parallelMachinesWeightedLateJobsDec 2 (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs 2 (by norm_num)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h]
    exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩
  · rw [← h]
    exact (partitionDec_bitEncode [1, 1]).mpr ⟨[1], (List.Sublist.refl [1]).cons 1, rfl⟩
  · rw [← h]
    rw [Bool.eq_false_iff]
    intro hx
    obtain ⟨s, -, hs⟩ := (partitionDec_bitEncode [1]).mp hx
    simp only [List.sum_cons, List.sum_nil] at hs
    omega
  · rw [← h]
    have bad : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, bad]

-- One machine.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    parallelMachinesWeightedLateJobsDec 1 (f (bitEncode ([3, 1, 2] : List ℕ))) = true := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs 1 le_rfl
  refine ⟨f, hf, ?_⟩
  rw [← h]
  exact (partitionDec_bitEncode [3, 1, 2]).mpr
    ⟨[3], (List.nil_sublist [1, 2]).cons_cons 3, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
