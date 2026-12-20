/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingMemNP

namespace CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

example : minimaxApprovalVotingDec ∈ Cslib.Complexity.NP := minimaxApprovalVoting_mem_NP

-- No votes: compare binary sizes without constructing a committee.
example : verify (bitEncode ((1024, [], 1024, 0) : MinimaxApprovalVotingInstance), []) = true := by
  decide +kernel

example : verify (bitEncode ((3, [], 4, 1) : MinimaxApprovalVotingInstance), []) = false := by
  decide +kernel

-- One empty ballot is different from no ballots.
example : verify (bitEncode ((0, [[]], 0, 0) : MinimaxApprovalVotingInstance), []) = true := by
  decide +kernel

private abbrev votes : List (List Bool) := [[true, false], [true, false], [true, true]]

-- A noncanonical encoding of two candidates, repeated votes and a tight radius.
example : verify (delimit [false] ++ bitEncode (votes, (1 : ℕ), (1 : ℕ)), [true, false]) =
    true := by
  have hx : bitDecode (α := MinimaxApprovalVotingInstance)
      (delimit [false] ++ bitEncode (votes, (1 : ℕ), (1 : ℕ))) = some (2, votes, 1, 1) := by
    decide +kernel
  rw [verify_iff hx]
  unfold WellFormed
  decide

-- The last vote rules out radius zero; the opposite committee misses the first vote by two.
example : verify (bitEncode ((2, votes, 1, 0) : MinimaxApprovalVotingInstance), [true, false]) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

example : verify (bitEncode ((2, votes, 1, 1) : MinimaxApprovalVotingInstance), [false, true]) =
    false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- Neither truncating the XOR nor ignoring the committee weight is sound.
example : verify (bitEncode ((2, votes, 1, 2) : MinimaxApprovalVotingInstance), [true]) =
    false := by decide +kernel

example : verify (bitEncode ((2, votes, 1, 2) : MinimaxApprovalVotingInstance), [true, true]) =
    false := by decide +kernel

example : verify (bitEncode ((2, [[true]], 1, 2) : MinimaxApprovalVotingInstance), [true, false]) =
    false := by decide +kernel

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := MinimaxApprovalVotingInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingMemNP
