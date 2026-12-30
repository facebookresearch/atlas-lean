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

The theorem in the form stated for the problem; the check on an instance with two opposite votes
over three candidates, accepting certificates and rejecting certificates that break one condition
each; and the check of a single vote, which rejects a repeated candidate.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP

open MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination

-- The theorem, in the form stated for the problem.
example : chamberlinCourantWinnerDeterminationDec ∈ Cslib.Complexity.NP :=
  chamberlinCourantWinnerDetermination_mem_NP

-- Two opposite votes over three candidates: the votes of the tests of
-- `CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationDefs`.
private abbrev votes : List (List ℕ) := [[0, 1, 2], [2, 1, 0]]

-- The committee `{0, 2}` gives each voter its top choice, at total misrepresentation `0`.
example : check (3, votes, 2, 1) [0, 2] = true := by decide

-- With committee size `1`, the two representatives are too many.
example : check (3, votes, 1, 1) [0, 2] = false := by decide

-- The candidate `0` for both voters, at positions `0` and `2`: the sum reaches the bound `2` and
-- exceeds the bound `1`.
example : check (3, votes, 1, 2) [0, 0] = true := by decide

example : check (3, votes, 1, 1) [0, 0] = false := by decide

-- A representative that is not a candidate is rejected, even when the bound allows its position.
example : check (3, votes, 2, 5) [3, 0] = false := by decide

-- Each voter needs exactly one representative.
example : check (3, votes, 1, 2) [0] = false := by decide

example : check (3, votes, 1, 2) [0, 0, 0] = false := by decide

-- An instance whose committee size exceeds the number of candidates is rejected.
example : check (3, votes, 4, 0) [0, 2] = false := by decide

-- An instance whose committee size is `0` is rejected, even without voters.
example : check (3, [], 0, 0) [] = false := by decide

-- The vote `2, 1, 0` is a ranking of three candidates; the vote `2, 1, 2` lists `2` twice.
example : voteOk 3 [2, 1, 0] = true := by decide

example : voteOk 3 [2, 1, 2] = false := by decide

end CSLibExtTest.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationMemNP
