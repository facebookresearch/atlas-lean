/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersMemNP

/-!
# Tests for the four-voter Kemeny score verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.KemenyScoreFourVotersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters

example : kemenyScoreFourVotersDec ∈ Cslib.Complexity.NP := kemenyScoreFourVoters_mem_NP

-- Against the proposed ranking `[0,1]`, two identical ballots each contribute one inversion.
private abbrev votes : List (List ℕ) := [[1, 0], [0, 1], [1, 0], [0, 1]]
private abbrev witness : Certificate := ([0, 1], [[(1, 0)], [], [(1, 0)], []])

example : verify (bitEncode (2, votes, (2 : ℕ)), bitEncode witness) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A lower budget fails even with all inversions listed.
example : verify (bitEncode (2, votes, (1 : ℕ)), bitEncode witness) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Listing the inversion twice for the first ballot cannot pay for the third ballot.
example : verify (bitEncode (2, votes, (2 : ℕ)),
    bitEncode (([0, 1], [[(1, 0), (1, 0)], [], [], []]) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Four empty ballots are valid, and no pair needs to be covered.
example : verify (bitEncode ((0 : ℕ), ([[], [], [], []] : List (List ℕ)), (0 : ℕ)),
    bitEncode (([], [[], [], [], []]) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Two distinct frames encoding `2` must not count as distinct candidates.
example : rankCheck (bitEncode (3 : ℕ))
    (delimit [false] ++ delimit [] ++ delimit [false, true]) = false := by
  decide +kernel

-- A lone continuation bit truncates either the instance or the certificate.
example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := ℕ × List (List ℕ) × ℕ) [true] = none := rfl
  simp [verify, h]

example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.KemenyScoreFourVotersMemNP
