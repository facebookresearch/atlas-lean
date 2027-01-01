/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetMemNP

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

open MetaMathlibExt.BitstringEncoding

example : feedbackArcSetDec ∈ Cslib.Complexity.NP := feedbackArcSet_mem_NP

-- There need not be any arcs, even with an arbitrarily large binary vertex count.
example (n : ℕ) : feedbackArcSetDec (bitEncode ((n, [], 0) : FeedbackArcSetInstance)) = true := by
  simp only [feedbackArcSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], List.range n, List.Perm.refl _, by simp⟩

-- One backward arc is affordable at equality, even with an isolated vertex.
example : feedbackArcSetDec (bitEncode ((3, [(2, 0), (0, 2)], 1) : FeedbackArcSetInstance)) =
    true := by
  simp only [feedbackArcSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, List.range 3, List.Perm.refl _, by decide⟩

-- Two distinct payloads for 2 give the same arc (2, 0), hence a malformed instance.
example : feedbackArcSetDec (delimit (bitEncode (3 : ℕ)) ++
    delimit (delimit (delimit [false]) ++ delimit (delimit [false, true]))) = false := by
  have h : bitDecode (α := FeedbackArcSetInstance) (delimit (bitEncode (3 : ℕ)) ++
      delimit (delimit (delimit [false]) ++ delimit (delimit [false, true]))) =
      some (3, [(2, 0), (2, 0)], 0) := by decide
  rw [feedbackArcSetDec, h]
  simp [WellFormed]

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
