/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP

/-!
# CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP: tests

The theorem in the form stated for the problem; the verifier on an instance with two opposite
votes over three candidates, accepting certificates and rejecting certificates that break one
condition each; and raw votes that write the candidate `2` in two ways, which decode to the same
number and which the distinctness check counts together.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination

-- The theorem, in the form stated for the problem.
example : chamberlinCourantWinnerDeterminationDec ∈ Cslib.Complexity.NP :=
  chamberlinCourantWinnerDetermination_mem_NP

-- Two opposite votes over three candidates: the votes of the tests of
-- `CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationDefs`.
private abbrev votes : List (List ℕ) := [[0, 1, 2], [2, 1, 0]]

-- The committee `{0, 2}` gives each voter its top choice: the certificate lists the candidates
-- `0` and `2`, the positions `0` and `0`, and the slack `1` for the bound `1`.
example : verify (bitEncode ((3, votes, 2, 1) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0, 2], [0, 0], 1) : List ℕ × List ℕ × ℕ)) = true := by
  decide

-- With committee size `1`, the two listed candidates are too many.
example : verify (bitEncode ((3, votes, 1, 1) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0, 2], [0, 0], 1) : List ℕ × List ℕ × ℕ)) = false := by
  decide

-- Position `0` of the second vote holds `2`, which is not listed.
example : verify (bitEncode ((3, votes, 1, 2) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0], [0, 0], 2) : List ℕ × List ℕ × ℕ)) = false := by
  decide

-- The candidate `0` for both voters, at positions `0` and `2`: the slack `0` makes the sum reach
-- the bound `2`, and the slack `1` overshoots it.
example : verify (bitEncode ((3, votes, 1, 2) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0], [0, 2], 0) : List ℕ × List ℕ × ℕ)) = true := by
  decide

example : verify (bitEncode ((3, votes, 1, 2) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0], [0, 2], 1) : List ℕ × List ℕ × ℕ)) = false := by
  decide

-- A position past the end of a vote is rejected.
example : verify (bitEncode ((3, votes, 1, 2) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0], [3, 0], 0) : List ℕ × List ℕ × ℕ)) = false := by
  decide

-- An instance whose committee size exceeds the number of candidates is rejected.
example : verify (bitEncode ((3, votes, 4, 0) : ChamberlinCourantWinnerDeterminationInstance),
    bitEncode (([0, 2], [0, 0], 0) : List ℕ × List ℕ × ℕ)) = false := by
  decide

-- The raw vote `[false]`, `[true]`, `c` over three candidates; `[false]` decodes to `2`, as does
-- its canonical code `[false, true]`.
private def rawVote (c : List Bool) : List Bool := delimit [false] ++ delimit [true] ++ delimit c

example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

-- With `c = []`, the vote is the ranking `2, 1, 0`: accepted.
example : voteOkRaw (encodeNat 3) (rawVote []) = true := by decide

-- With `c = [false, true]`, the vote lists `2` twice: rejected, although its three frames differ.
example : voteOkRaw (encodeNat 3) (rawVote [false, true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP
