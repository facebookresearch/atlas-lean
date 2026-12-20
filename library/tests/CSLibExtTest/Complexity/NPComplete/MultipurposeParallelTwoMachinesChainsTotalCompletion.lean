/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

/-! # Tests for the reduction to two-machine scheduling with chains and total completion time -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec multipurposeParallelTwoMachinesChainsTotalCompletionDec :=
  satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsTotalCompletion

-- The empty list gives just the two crossed pairs, with no load to balance.
example : multipurposeParallelTwoMachinesChainsTotalCompletionDec (bitEncode (gadget [])) =
    true := by
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, formed, gadget_correct,
    MetaMathlibExt.Complexity.NPComplete.Partition.PartitionFeasible]

-- Equal occurrences can be separated and the zero weight adds no imbalance.
example : multipurposeParallelTwoMachinesChainsTotalCompletionDec
    (bitEncode (gadget [0, 2, 2])) = true := by
  simp only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq, formed, true_and, gadget_correct]
  exact ⟨[2], by simp, rfl⟩

-- A truncated SUBSET SUM frame is sent to the singleton list `[1]` before scheduling.
example : MetaMathlibExt.Complexity.NPComplete.Partition.reduceFromSubsetSum [true] =
    bitEncode ([1] : List ℕ) := rfl

-- One weight of 1 gives the following jobs, arcs and exact cost bound.
example : gadget [1] =
    ((2, [[(7, [1])], [(7, [2])], [(5, [1])], [(5, [2])],
      [(2, [1, 2])], [(3, [1, 2])]], 49), [(2, 1), (3, 0)]) := by
  unfold gadget shop
  rw [cost_eq]
  rfl

-- No split of the last two jobs balances the loads.
example : multipurposeParallelTwoMachinesChainsTotalCompletionDec (bitEncode (gadget [1])) =
    false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq, formed, true_and, gadget_correct]
  rintro ⟨s, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
