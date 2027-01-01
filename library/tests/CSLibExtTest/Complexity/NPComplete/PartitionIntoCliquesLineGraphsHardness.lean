/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the SAT reduction to partition into cliques on line graphs -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphsHardness

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs
open Cslib.Complexity.Karp (encodeKG)

example : Cslib.Complexity.NPComplete partitionIntoCliquesLineGraphsDec :=
  .mk partitionIntoCliquesLineGraphs_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_partitionIntoCliquesLineGraphs)

-- One edge becomes a path with three edges. Its line graph is the path 1, 0, 2.
example : target [(0, 1)] 1 = (3, [(0, 1), (0, 2)], 2) := by decide

-- Two edges with a common endpoint: the ends 2 and 4 meet there, joining the two paths.
example : target [(0, 1), (1, 2)] 1 = (6, [(0, 1), (0, 2), (2, 4), (3, 4), (3, 5)], 3) := by
  decide

-- A triangle has a cover with two vertices, but none with one.
private abbrev triangle : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

example : partitionIntoCliquesLineGraphsDec (bitEncode (convert (3, triangle, 2, 1))) = true :=
  (convert_iff (by decide)).mpr ⟨by decide, {0, 1}, by decide, by decide⟩

example : partitionIntoCliquesLineGraphsDec (bitEncode (convert (3, triangle, 1, 0))) = false := by
  rw [Bool.eq_false_iff, ne_eq, convert_iff (by decide)]
  rintro ⟨-, s, hs, h⟩
  have h₀ := h (0, 1) (by simp)
  have h₁ := h (0, 2) (by simp)
  have h₂ := h (1, 2) (by simp)
  have same := Finset.card_le_one.mp hs
  grind

-- More cover vertices than vertices, and a graph without edges.
example : convert (2, [(0, 1)], 3, 3) = answer false := by decide
example : convert (3, [], 0, 0) = answer true := by decide

-- The empty string, and a graph on three vertices with only one of its three pair bits.
example : reduce [] = bitEncode (answer false) := by decide
example : reduce (encodeKG 1 3 [true]) = bitEncode (answer false) := by decide

example : partitionIntoCliquesLineGraphsDec (bitEncode (answer true)) = true := answer_eq _
example : partitionIntoCliquesLineGraphsDec (bitEncode (answer false)) = false := answer_eq _

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesLineGraphsHardness
