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

private def input : Word := delimit (bitEncode ([[0, 2], [2, 0]] : List (List ℕ))) ++
  [false, false, false]

-- The last field is a noncanonical encoding of eight.
example : bitDecode (α := TravelingTournamentInstance) input = some ([[0, 2], [2, 0]], 8) := by
  decide

private def sample (u : ℕ) : Word := ticket 2 1 u (fun a b => if a = b then 0 else 2)
  (fun t _ => 1 - t) (fun t r => if t = r then 0 else 1) (fun t r => 2 + 2 * (t + r))

example : inspectTicket input (sample 8) := by
  simp only [inspectTicket, sample, ticket, slot_pack, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Computability.decode_encodeNat,
    audit, square, covers, metric, matchesOk, accounting, eachIdx, someIdx]
  repeat' apply And.intro
  all_goals decide +kernel

-- A total omitting the last return cannot pass the accounting check.
example : ¬inspectTicket input (sample 6) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hu⟩
  simp only [sample, ticket, slot_pack, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Computability.decode_encodeNat] at hu
  exact absurd hu (by decide +kernel)

-- Repeating an index cannot stand in for covering every round.
example : ¬covers (pack [[], [], Computability.encodeNat 2]) 2 := by
  unfold covers eachIdx
  decide

example : unconstrainedTravelingTournamentDec ∈ Cslib.Complexity.NP :=
  unconstrainedTravelingTournament_mem_NP

end CSLibExtTest.Complexity.NPComplete.UnconstrainedTravelingTournamentMemNP
