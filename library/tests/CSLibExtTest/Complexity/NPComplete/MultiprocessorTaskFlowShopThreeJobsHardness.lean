/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsMemNP

/-! # Tests for the reduction from SAT to MPT FLOW SHOP WITH THREE JOBS -/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsHardness

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MultiprocessorTaskFlowShopThreeJobs

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete multiprocessorTaskFlowShopThreeJobsDec :=
  .mk multiprocessorTaskFlowShopThreeJobs_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskFlowShopThreeJobs)

-- The instance built from the single number `1`.
example : gadget [1] =
    (10, [[0, 2], [3], [0, 4], [0, 5], [1, 6], [1, 7], [8], [0, 1, 9]],
      [[3, 6, 6, 3, 0, 0, 0, 0], [0, 0, 0, 0, 6, 6, 6, 0], [0, 0, 0, 0, 0, 0, 0, 2]], 19) := rfl

-- An odd sum gives a well-formed instance in which no schedule meets the bound.
example : WellFormed (gadget [1]) ∧
    ¬MultiprocessorTaskFlowShopThreeJobsFeasible (gadget [1]) := by
  refine ⟨gadget_wellFormed (by simp), fun h => ?_⟩
  obtain ⟨s, _, hs⟩ := (gadget_feasible _).mp h
  simp at hs

private theorem reduce_encode (l : List ℕ) :
    multiprocessorTaskFlowShopThreeJobsDec (reduce (bitEncode l)) = true ↔
      Partition.PartitionFeasible l := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]

-- `3 = 1 + 2`, and the empty list, whose own instance would have no stages, is a yes-instance too.
example : multiprocessorTaskFlowShopThreeJobsDec (reduce (bitEncode [1, 2, 3])) = true :=
  (reduce_encode _).mpr ⟨[3], by decide, rfl⟩

example : multiprocessorTaskFlowShopThreeJobsDec (reduce (bitEncode ([] : List ℕ))) = true :=
  (reduce_encode _).mpr ⟨[], .slnil, rfl⟩

-- The sum of `1` and `3` is even, but no sublist has sum `2`.
example : multiprocessorTaskFlowShopThreeJobsDec (reduce (bitEncode [1, 3])) = false := by
  rw [Bool.eq_false_iff, ne_eq, reduce_encode]
  have h : ∀ s ∈ [1, 3].sublists, s.sum * 2 ≠ [1, 3].sum := by decide
  exact fun ⟨s, hs, he⟩ => h s (List.mem_sublists.mpr hs) he

-- A lone continuation bit encodes no list.
example : multiprocessorTaskFlowShopThreeJobsDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsHardness
