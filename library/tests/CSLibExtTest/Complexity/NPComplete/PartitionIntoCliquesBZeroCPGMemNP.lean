/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGMemNP

/-!
# Tests for PARTITION INTO CLIQUES on B₀-CPG graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open MetaMathlibExt.BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance)

example : partitionIntoCliquesBZeroCPGDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesBZeroCPG_mem_NP

-- A large edgeless graph needs no rows, but still needs one block per vertex.
example : partitionTest (bitEncode ((1024, [], 1024) : PartitionIntoCliquesInstance))
    (bitEncode (1024, 0, 0, ([] : List (ℕ × ℕ)))) = true := by decide

example : partitionTest (bitEncode ((1024, [], 1023) : PartitionIntoCliquesInstance))
    (bitEncode (1024, 0, 0, ([] : List (ℕ × ℕ)))) = false := by decide

private def input := bitEncode ((3, [(2, 0)], 2) : PartitionIntoCliquesInstance)

-- The graph check asks for one independent vertex, irrespective of the clique bound.
example : graphQuery input = bitEncode ((3, [(2, 0)], 1) : PartitionIntoCliquesInstance) := by
  decide

-- Even a graph verifier accepting every string cannot use more than its own budget.
example (y : List Bool) : verify 0 (fun _ => true) (input, delimit [true] ++ y) = false := by
  simp [verify]

example (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) (w : List Bool) :
    verify p V ([true], w) = false := by
  have bad : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [verify, bad]

-- One edge in reverse order and one omitted vertex.
example : partitionTest input (bitEncode (1, 1, 2, [(0, 0), (2, 0)])) = true := by decide

-- Neither a missing edge nor a repeated vertex can save a block.
example : partitionTest input (bitEncode (1, 1, 2, [(0, 0), (1, 0)])) = false := by decide

example : partitionTest input (bitEncode (1, 1, 2, [(0, 0), (0, 0)])) = false := by decide

-- The row count and the label bound are both checked.
example : partitionTest input (bitEncode (1, 1, 2, [(0, 0)])) = false := by decide

example : partitionTest input (bitEncode (1, 1, 2, [(0, 1), (2, 1)])) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
