/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KemenyScore.KemenyScoreInstance) :
    kemenyScoreFourVotersDec (bitEncode i) = true ↔ WellFormed i ∧ KemenyScore.KemenyScoreFeasible i := by
  simp [kemenyScoreFourVotersDec, bitDecode_bitEncode]

/-- Two candidates and four voters who agree. -/
private abbrev agree : KemenyScore.KemenyScoreInstance := (2, [[0, 1], [0, 1], [0, 1], [0, 1]], 0)

/-- Two candidates and four voters split two against two, with bound `1`. -/
private abbrev split : KemenyScore.KemenyScoreInstance := (2, [[0, 1], [0, 1], [1, 0], [1, 0]], 1)

/-- Either ranking of two candidates disagrees with two of the four ballots. -/
private theorem split_not_feasible : ¬ KemenyScore.KemenyScoreFeasible split := by
  rintro ⟨π, hπ, hle⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, π = [a, b] := by
    match π, hπ.length_eq with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have ha : a < 2 := by simpa using hπ.subset (List.mem_cons_self ..)
  have hb : b < 2 := by simpa using hπ.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd hπ (by decide)
    | exact absurd hle (by decide)

/-- The decision problem accepts four agreeing voters with bound `0`. -/
example : kemenyScoreFourVotersDec (bitEncode agree) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed KemenyScore.WellFormed; decide,
    ⟨[0, 1], by decide, by decide⟩⟩

/-- It rejects four voters split two against two with bound `1`: every ranking costs `2`. -/
example : WellFormed split ∧ kemenyScoreFourVotersDec (bitEncode split) = false :=
  ⟨by unfold WellFormed KemenyScore.WellFormed; decide, by
    simp [kemenyScoreFourVotersDec, bitDecode_bitEncode, split_not_feasible]⟩

/-- It rejects three agreeing voters: the instance is feasible, and only the requirement of
exactly four voters rejects it. -/
example : KemenyScore.KemenyScoreFeasible
      ((2, [[0, 1], [0, 1], [0, 1]], 0) : KemenyScore.KemenyScoreInstance) ∧
    kemenyScoreFourVotersDec
      (bitEncode ((2, [[0, 1], [0, 1], [0, 1]], 0) : KemenyScore.KemenyScoreInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[0, 1], [0, 1], [0, 1]], 0) : KemenyScore.KemenyScoreInstance) :=
    fun h => absurd h.2 (by decide)
  exact ⟨⟨[0, 1], by decide, by decide⟩, by
    simp [kemenyScoreFourVotersDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: four voters, one of whom ranks only one candidate. -/
example : ¬ WellFormed ((2, [[0, 1], [0, 1], [0, 1], [0]], 0) : KemenyScore.KemenyScoreInstance) :=
  fun h => absurd h.1 (by unfold KemenyScore.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : kemenyScoreFourVotersDec [true] = false := by
  have h : bitDecode (α := KemenyScore.KemenyScoreInstance) [true] = none := rfl
  simp [kemenyScoreFourVotersDec, h]

end MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters
