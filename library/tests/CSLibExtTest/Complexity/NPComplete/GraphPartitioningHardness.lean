/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphPartitioningHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to GRAPH PARTITIONING: tests

The map from PARTITION instances to GRAPH PARTITIONING instances on small lists. The items
`1, 0, 1` keep the two nonzero items, which become two vertices of weight `1` joined by an edge of
length `1`, with block bound `1` and cut bound `1`; that instance is a yes-instance. Zero items
alone give the fixed yes-instance, and an odd total gives the malformed instance. The single item
`2` becomes one vertex of weight `2` with block bound `1`, a no-instance, as the list `2` cannot be
split into two halves. NP-hardness follows from the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphPartitioningHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete GraphPartitioning
open Cslib.Complexity

-- The items `1, 0, 1`: two vertices of weight `1`, one edge of length `1`, `K = J = 1`.
example : toGraph (items [1, 0, 1]) = (2, [1, 1], [(0, 1, 1)], 1, 1) := by decide

-- Zero items alone: the fixed yes-instance.
example : toGraph (items [0, 0]) = (1, [1], [], 1, 1) := by decide

-- An odd total: the malformed instance.
example : toGraph (items [1, 2]) = (0, [], [], 0, 0) := by decide

-- The single item `2`: one vertex of weight `2` and block bound `1`.
example : toGraph (items [2]) = (1, [2], [], 1, 1) := by decide

-- Splitting the two vertices of weight `1` cuts the edge of length `1`, within both bounds.
example : graphPartitioningDec
    (bitEncode ((2, [1, 1], [(0, 1, 1)], 1, 1) : GraphPartitioningInstance)) = true := by
  simp only [graphPartitioningDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun v => v, fun b => ?_, by decide⟩
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> decide
  · rw [Finset.sum_eq_zero fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      omega]
    exact Nat.zero_le _

-- The vertex of weight `2` exceeds the block bound `1` in every partition.
example : graphPartitioningDec
    (bitEncode ((1, [2], [], 1, 1) : GraphPartitioningInstance)) = false := by
  simp only [graphPartitioningDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨c, hc, -⟩
  have h := hc (c 0)
  simp [Finset.sum_filter] at h

-- SAT reduces to GRAPH PARTITIONING, so the problem is NP-hard.
example : NPHard graphPartitioningDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_graphPartitioning

end CSLibExtTest.Complexity.NPComplete.GraphPartitioningHardness
