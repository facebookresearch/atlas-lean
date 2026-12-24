/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsMemNP

/-!
# Tests for sparse clique partitions on line graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesInstance)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs

example : partitionIntoCliquesLineGraphsDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesLineGraphs_mem_NP

-- The completion map keeps the edges and replaces the bound by the square of the order.
example : completionInput (bitEncode ((4, [(2, 1)], 3) : PartitionIntoCliquesInstance)) =
    bitEncode ((4, [(2, 1)], 16) : PartitionIntoCliquesInstance) := by decide

-- A large graph with just one edge saves one block, regardless of edge orientation.
example : check (bitEncode ((2 ^ 64, [(1, 0)], 2 ^ 64 - 1) : PartitionIntoCliquesInstance))
    (bitEncode ((1, 2, [(0, 0), (1, 0)]) : Cert)) = true := by
  rw [check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, Agree]

-- Even with no listed vertices, all the implicit singletons count against the budget.
example : check (bitEncode ((10, [], 9) : PartitionIntoCliquesInstance))
    (bitEncode ((0, 0, []) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid]

-- A path is a line graph but not one clique.
example : check (bitEncode ((3, [(0, 1), (1, 2)], 1) : PartitionIntoCliquesInstance))
    (bitEncode ((1, 3, [(0, 0), (1, 0), (2, 0)]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, Agree]

-- Repeating a vertex must not buy extra savings, even by using a second label.
example : check (bitEncode ((4, [(0, 1)], 3) : PartitionIntoCliquesInstance))
    (bitEncode ((2, 3, [(0, 0), (1, 0), (0, 1)]) : Cert)) = false := by
  rw [Bool.eq_false_iff, ne_eq, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, Agree]

-- No partition certificate can rescue a malformed input.
example : check [] (bitEncode ((0, 0, []) : Cert)) = false := by decide

-- The first certificate cannot borrow length from the assignment table's budget.
example (x t : List Bool) : verify 0 (fun _ => true)
    (x, delimit [true] ++ t) = false := by
  simp [verify]

-- Even with one block per vertex, repeated edges are malformed.
example : partitionIntoCliquesLineGraphsDec
    (bitEncode ((2, [(0, 1), (0, 1)], 2) : PartitionIntoCliquesInstance)) = false := by
  simp [partitionIntoCliquesLineGraphsDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques.WellFormed]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphsMemNP
