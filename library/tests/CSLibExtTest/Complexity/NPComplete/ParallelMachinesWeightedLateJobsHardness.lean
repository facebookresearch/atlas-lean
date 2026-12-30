/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsHardness

/-!
# Tests of the reduction from PARTITION to `Pm||Σw_iU_i`

The `UniformMachinesWeightedLateJobsHardness` tests cover the shared instance and bit writers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open BitstringEncoding Partition

-- The empty PARTITION instance, a balanced pair, an odd total and a truncated frame.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    parallelMachinesWeightedLateJobsDec 2 (f []) = true ∧
    parallelMachinesWeightedLateJobsDec 2 (f (bitEncode ([1, 1] : List ℕ))) = true ∧
    parallelMachinesWeightedLateJobsDec 2 (f (bitEncode ([1] : List ℕ))) = false ∧
    parallelMachinesWeightedLateJobsDec 2 (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs 2 (by decide)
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
