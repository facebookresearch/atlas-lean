/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KemenyScoreMemNP

/-!
# KEMENY SCORE belongs to NP: tests

Three candidates and the ballots `0, 1, 2` and `1, 0, 2`, which order the candidates `0` and `1`
differently. The ranking `0, 1, 2` has one inversion against the second ballot and passes the check
with the bound `1`; it fails with the bound `0`. The ranking `2, 1, 0`, which has more inversions, a
list that repeats a candidate, a list that misses a candidate and an instance with a ballot that is
not a ranking fail as well. A raw instance that writes the candidate `2` of the first ballot as the
noncanonical numeral `[false]` decodes to the same instance and is a yes-instance too. Without
ballots the check passes with the empty certificate whatever the number of candidates.
-/

namespace CSLibExtTest.Complexity.NPComplete.KemenyScoreMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KemenyScore

example : kemenyScoreDec ∈ Cslib.Complexity.NP :=
  kemenyScore_mem_NP

-- Three candidates, the ballots `0, 1, 2` and `1, 0, 2`, and the bound `1`.
private abbrev twoBallots : KemenyScoreInstance := (3, [[0, 1, 2], [1, 0, 2]], 1)

example : check twoBallots [0, 1, 2] = true := by
  decide

-- A passing certificate makes the instance well formed and feasible.
example : WellFormed twoBallots ∧ KemenyScoreFeasible twoBallots :=
  check_sound (π := [0, 1, 2]) (by decide)

-- With the bound `0` the one inversion is too many.
example : check (3, [[0, 1, 2], [1, 0, 2]], 0) [0, 1, 2] = false := by
  decide

-- The ranking `2, 1, 0` has three inversions against the first ballot and two against the second.
example : check twoBallots [2, 1, 0] = false := by
  decide

example : check (3, [[0, 1, 2], [1, 0, 2]], 5) [2, 1, 0] = true := by
  decide

example : check (3, [[0, 1, 2], [1, 0, 2]], 4) [2, 1, 0] = false := by
  decide

-- A list that repeats `1` and misses `2` fails, and so does a list that only misses `2`.
example : check twoBallots [0, 1, 1] = false := by
  decide

example : check twoBallots [0, 1] = false := by
  decide

-- A ballot that repeats `1` and misses `2` is not a ranking, so the instance fails.
example : check (3, [[0, 1, 2], [1, 0, 1]], 9) [0, 1, 2] = false := by
  decide

-- The first ballot with the candidate `2` written as `[false]`, which decodes to `2` but is not
-- the canonical numeral `[false, true]`.
private abbrev ballotRaw : List Bool :=
  delimit [] ++ (delimit [true] ++ delimit [false])

private abbrev instanceRaw : List Bool :=
  delimit (bitEncode 3) ++
    (delimit (delimit ballotRaw ++ delimit (bitEncode [1, 0, 2])) ++ bitEncode 1)

example : instanceRaw ≠ bitEncode twoBallots := by
  decide

private theorem decode_instanceRaw : bitDecode instanceRaw = some twoBallots := by
  decide

example : kemenyScoreDec instanceRaw = true := by
  simpa [kemenyScoreDec, decode_instanceRaw] using
    check_sound (i := twoBallots) (π := [0, 1, 2]) (by decide)

-- Without ballots the check passes with the empty certificate.
example : check ((2 ^ 64, [], 5) : KemenyScoreInstance) [] = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.KemenyScoreMemNP
