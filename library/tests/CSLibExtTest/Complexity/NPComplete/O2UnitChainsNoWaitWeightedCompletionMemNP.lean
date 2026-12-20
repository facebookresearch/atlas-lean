/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

open MetaMathlibExt.BitstringEncoding

example : o2UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  o2UnitChainsNoWaitWeightedCompletion_mem_NP

-- The second job runs in the opposite order after the first one finishes.
-- The two cost increments are 3 * 2 and 5 * 4.
private def checkTwo (ids times totals : List ℕ) : Prop :=
  inspect (bitEncode [3, 5]) (bitEncode [(0, 1)]) 26 (bitEncode ids) (bitEncode times)
    (bitEncode [1, 2]) (bitEncode totals)

example : checkTwo [0, 1, 2] [0, 3] [0, 6, 26] := by
  unfold checkTwo inspect separate sweep
  simp [tags, bitDecode_bitEncode]
  repeat' apply And.intro
  all_goals decide

-- A gap in the index list fails even when the times and costs are correct.
example : ¬ checkTwo [0, 2] [0, 3] [0, 6, 26] := by
  unfold checkTwo inspect separate sweep
  simp [tags, bitDecode_bitEncode]
  decide

-- Even with every index present, the last increment must cover the full product.
example : ¬ checkTwo [0, 1, 2] [0, 3] [0, 6, 25] := by
  intro h
  have hjob := visit (bitDecode_bitEncode ([3, 5] : List ℕ)) h.2.2.2.2.2 ⟨1, by decide⟩
  exact absurd hjob.2.1 (by decide)

-- A gap between the operations fails the no-wait check, even for zero weight.
example : ¬ inspect (bitEncode [0]) [] 0 (bitEncode [0, 1]) (bitEncode [0]) (bitEncode [2])
    (bitEncode [0, 0]) := by
  unfold inspect separate sweep
  simp [tags, bitDecode_bitEncode]
  decide

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
