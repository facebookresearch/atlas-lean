/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs

namespace CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

-- Selecting the first candidate misses the second voter's approval by exactly one bit.
example : minimaxApprovalVotingDec
    (bitEncode ((2, [[true, false], [true, true]], 1, 1) : MinimaxApprovalVotingInstance)) =
    true := by
  simp only [minimaxApprovalVotingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun j => decide (j.val = 0), ?_, ?_⟩ <;> decide

-- A wide distance bound does not excuse a short ballot.
example : minimaxApprovalVotingDec
    (bitEncode ((2, [[true]], 1, 2) : MinimaxApprovalVotingInstance)) = false := by
  have h : ¬WellFormed (2, [[true]], 1, 2) := by unfold WellFormed; decide
  simp [minimaxApprovalVotingDec, bitDecode_bitEncode, h]

example : minimaxApprovalVotingDec [true] = false := by
  have h : bitDecode (α := MinimaxApprovalVotingInstance) [true] = none := rfl
  simp [minimaxApprovalVotingDec, h]

end CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingDefs
