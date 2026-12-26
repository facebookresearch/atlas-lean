/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocksMemNP

/-!
# Tests for the NP verifier of CONTINUOUS MULTIPLE CHOICE KNAPSACK with small blocks

The block check accepts the encoding of an instance whose blocks have one and two elements, and
rejects one with a block of three elements.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks

open ContinuousMultipleChoiceKnapsack (ContinuousMultipleChoiceKnapsackInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

-- Blocks of two and one elements pass the block check.
example : smallBlocks (bitEncode (([[(1, 1), (2, 2)], [(3, 3)]], 4, 2) :
    ContinuousMultipleChoiceKnapsackInstance)) = true :=
  (smallBlocks_iff (bitDecode_bitEncode _)).mpr (by decide)

-- A block of three elements fails it.
example : smallBlocks (bitEncode (([[(1, 1), (2, 2), (3, 3)]], 4, 2) :
    ContinuousMultipleChoiceKnapsackInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, smallBlocks_iff (bitDecode_bitEncode _)]
  decide

-- On every input, the decision problem is the unrestricted problem with the block check.
example (x : List Bool) : continuousMultipleChoiceKnapsackTwoElementBlocksDec x = true ↔
    ContinuousMultipleChoiceKnapsack.continuousMultipleChoiceKnapsackDec x = true ∧
      smallBlocks x = true :=
  accept_iff x

example : continuousMultipleChoiceKnapsackTwoElementBlocksDec ∈ Cslib.Complexity.NP :=
  continuousMultipleChoiceKnapsackTwoElementBlocks_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackTwoElementBlocks
