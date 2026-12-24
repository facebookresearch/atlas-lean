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
differently. The certificate of the ranking `0, 1, 2` lists the pair `(1, 0)` for the second
ballot and passes the check with the bound `1`, on the decoded instance and, through
`checkRaw_of_check`, on bit strings; it fails with the bound `0`, without that pair, and with a
candidate list that repeats a candidate. A raw instance that writes the candidate `2` of the first
ballot as the noncanonical numeral `[false]` decodes to the same instance and passes the raw check
with the same certificate, while a candidate list that writes `2` that way fails `canonRaw`; the
multiplicity check alone would count the two numerals of `2` as different. Without ballots the
check passes with the empty certificate whatever the number of candidates.
-/

namespace CSLibExtTest.Complexity.NPComplete.KemenyScoreMemNP

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck)
open MetaMathlibExt.Complexity.NPComplete.KemenyScore

-- Three candidates, the ballots `0, 1, 2` and `1, 0, 2`, and the bound `1`.
private abbrev twoBallots : KemenyScoreInstance := (3, [[0, 1, 2], [1, 0, 2]], 1)

-- The certificate of the ranking `0, 1, 2`: the candidates, the ranking and its table of
-- positions, the tables of the two ballots, and the pairs that each ballot orders differently
-- from the ranking.
private abbrev rankCert : Certificate :=
  ([0, 1, 2], [0, 1, 2], [0, 1, 2], [[0, 1, 2], [1, 0, 2]], [[], [(1, 0)]])

example : check twoBallots rankCert = true := by
  decide

example : checkRaw (bitEncode twoBallots) (bitEncode rankCert) = true :=
  checkRaw_of_check (bitDecode_bitEncode _) (by decide)

-- A passing certificate makes the instance well formed and feasible.
example : WellFormed twoBallots ∧ KemenyScoreFeasible twoBallots :=
  check_sound (c := rankCert) (by decide)

-- With the bound `0` the one listed pair is too many.
example : check (3, [[0, 1, 2], [1, 0, 2]], 0) rankCert = false := by
  decide

-- Without the pair `(1, 0)` the second ballot is not covered.
example : check twoBallots ([0, 1, 2], [0, 1, 2], [0, 1, 2], [[0, 1, 2], [1, 0, 2]], [[], []]) =
    false := by
  decide

-- A candidate list that repeats `1` and misses `2` fails.
example : check twoBallots ([0, 1, 1], [0, 1, 2], [0, 1, 2], [[0, 1, 2], [1, 0, 2]],
    [[], [(1, 0)]]) = false := by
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

example : checkRaw instanceRaw (bitEncode rankCert) = true :=
  checkRaw_of_check decode_instanceRaw (by decide)

-- The raw check asks for canonical numerals in the candidate list.
example : canonRaw (bitEncode ([0, 1, 2] : List ℕ)) = true := by
  decide

example : canonRaw ballotRaw = false := by
  decide

-- The two numerals of `2` are different frames for the multiplicity check.
example : countCheck false (delimit [false] ++ delimit [false, true]) [true, true] = true := by
  decide

example : decodeNat [false] = decodeNat [false, true] := by
  decide

-- Without ballots the check passes with the empty certificate.
example : check ((2 ^ 64, [], 5) : KemenyScoreInstance) ([], [], [], [], []) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.KemenyScoreMemNP
