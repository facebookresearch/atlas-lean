/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open MetaMathlibExt.BitstringEncoding

example : continuousMultipleChoiceKnapsackDec ∈ Cslib.Complexity.NP :=
  continuousMultipleChoiceKnapsack_mem_NP

-- One whole item and one third of an item larger than the capacity.
example : valid ([[(1, 4)], [(3, 6), (1, 1)]], 2, 6) (3, [(3, 12), (3, 6)]) := by
  simp [valid, validBlock, compatible]

-- Overstating the value at the same weight fails the raw block check.
example : blockOK (bitEncode (3 : ℕ)) (bitEncode ((3, 7) : Pair))
    (bitEncode ([(3, 6), (1, 1)] : List Pair)) = false := by
  rw [Bool.eq_false_iff, ne_eq, block_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  change ¬validBlock 3 (3, 7) [(3, 6), (1, 1)]
  simp [validBlock, compatible]

-- Zero weight still requires a choice, and an unchosen malformed item invalidates its block.
example : ¬validBlock 1 (0, 0) [] ∧ ¬validBlock 1 (1, 1) [(1, 1), (0, 1)] := by
  simp [validBlock]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
