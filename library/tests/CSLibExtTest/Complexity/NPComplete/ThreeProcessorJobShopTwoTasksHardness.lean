/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksHardness

/-! Tests for the reduction to three-processor shops with two tasks per job. -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open BitstringEncoding JobShopScheduling

-- A zero total leaves just two jobs, including two zero-length tasks on processor 3.
example : JobShopSchedulingFeasible (3, [[(1, 1), (0, 3)], [(0, 3), (1, 2)]], 1) := by
  apply (feasible_iff [0]).mpr
  exact ⟨[], List.nil_sublist _, rfl⟩

-- The two equal weights remain distinct jobs, but no job is emitted for zero.
example : instanceOf [1, 0, 1] = (3, [[(7, 1), (4, 3)], [(4, 3), (7, 2)],
    [(2, 1), (2, 2)], [(2, 1), (2, 2)]], 13) := rfl

example : threeProcessorJobShopTwoTasksDec (reducePartition (bitEncode [1, 0, 1])) = true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[1], (List.nil_sublist _).cons_cons 1, rfl⟩

example : threeProcessorJobShopTwoTasksDec (reducePartition (bitEncode [1])) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, hs⟩
  change s.sum * 2 = 1 at hs
  omega

-- An unterminated frame is not the empty list of weights.
example : threeProcessorJobShopTwoTasksDec (reducePartition [true]) = false := by
  rw [← reduce_correct]
  rfl

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec threeProcessorJobShopTwoTasksDec :=
  satDec_polyManyOneRed_threeProcessorJobShopTwoTasks

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
