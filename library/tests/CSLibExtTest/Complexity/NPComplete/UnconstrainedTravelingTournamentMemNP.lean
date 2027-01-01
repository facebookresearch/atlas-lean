/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentMemNP

/-!
# Tests for the unconstrained traveling tournament verifier

Two teams at distance two play at team one's venue first and team zero's second. The mileage
at the four matches in team-major order is `2, 4, 4, 6`; the final return home brings it to `8`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnconstrainedTravelingTournamentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament

private def input : List Bool := delimit (bitEncode ([[0, 2], [2, 0]] : List (List ℕ))) ++
  [false, false, false]

-- The last field is a noncanonical encoding of eight.
example : bitDecode (α := TravelingTournamentInstance) input = some ([[0, 2], [2, 0]], 8) := by
  decide

private def sample : Table := table 2 (fun t _ => 1 - t) (fun t r => t != r)

example : sample = [[(1, false), (1, true)], [(0, true), (0, false)]] := by decide

example : Accepts ([[0, 2], [2, 0]], 8) sample := by
  unfold Accepts WellFormed IsDoubleRoundRobin
  decide

-- A bound that omits the last return is too small for this schedule.
example : ¬Accepts ([[0, 2], [2, 0]], 6) sample := by
  unfold Accepts WellFormed IsDoubleRoundRobin
  decide

-- Repeating the first round cannot stand in for the second.
example : ¬Accepts ([[0, 2], [2, 0]], 8) [[(1, false), (1, false)], [(0, true), (0, true)]] := by
  unfold Accepts WellFormed IsDoubleRoundRobin
  decide

-- Neither can leaving it out.
example : ¬Accepts ([[0, 2], [2, 0]], 8) [[(1, false)], [(0, true)]] := by
  unfold Accepts WellFormed IsDoubleRoundRobin
  decide

example : unconstrainedTravelingTournamentDec ∈ Cslib.Complexity.NP :=
  unconstrainedTravelingTournament_mem_NP

end CSLibExtTest.Complexity.NPComplete.UnconstrainedTravelingTournamentMemNP
