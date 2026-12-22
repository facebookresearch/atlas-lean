/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates

/-!
# Tests for plurality control by adding candidates

A four-candidate election distinguishes successful control, an unchanged losing election,
and a tie after adding one spoiler. Additional tests cover malformed and undecodable inputs
and specialize NP-hardness to the target decision problem itself.
-/

@[expose] public section

namespace CSLibExtTest.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates

open MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates
open MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates
  (IsUniquePluralityWinner pluralityScore)
open MetaMathlibExt.BitstringEncoding

private def voters : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3],
    [1, 0, 2, 3], [1, 0, 2, 3], [2, 1, 0, 3], [3, 1, 0, 2]]

private def instanceWithBudget (k : ℕ) :
    PluralityConstructiveControlAddingCandidatesInstance := (4, [0, 1], 0, voters, k)

-- Both spoilers divert enough votes to make candidate zero the unique winner.
example : pluralityConstructiveControlAddingCandidatesDec
    (bitEncode (instanceWithBudget 2)) = true := by
  simp only [pluralityConstructiveControlAddingCandidatesDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨?_, {2, 3}, by decide, by decide, ?_⟩
  · unfold WellFormed instanceWithBudget voters
    decide
  · unfold IsUniquePluralityWinner
    decide

-- Adding just candidate two produces a strict-winner failure: zero and one tie.
example : pluralityScore voters {0, 1, 2} 0 = pluralityScore voters {0, 1, 2} 1 ∧
    ¬ IsUniquePluralityWinner voters {0, 1, 2} 0 := by
  unfold IsUniquePluralityWinner
  decide

-- Without permission to add a candidate, the registered rival wins.
example : pluralityConstructiveControlAddingCandidatesDec
    (bitEncode (instanceWithBudget 0)) = false := by
  simp only [pluralityConstructiveControlAddingCandidatesDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, E, _, hk, hp⟩
  have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
  subst E
  have h := hp.2 1 (by decide) (by decide)
  exact (by decide : ¬ pluralityScore voters {0, 1} 1 < pluralityScore voters {0, 1} 0) h

-- A preference list omitting a candidate is malformed even if the preferred candidate leads.
example : pluralityConstructiveControlAddingCandidatesDec
    (bitEncode ((4, [0, 1], 0, [[0, 1, 2]], 2) :
      PluralityConstructiveControlAddingCandidatesInstance)) = false := by
  simp only [pluralityConstructiveControlAddingCandidatesDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  have hmalformed : ¬ WellFormed (4, [0, 1], 0, [[0, 1, 2]], 2) := by
    unfold WellFormed
    decide
  exact fun h => hmalformed h.1

example : pluralityConstructiveControlAddingCandidatesDec [true, true, true] = false := rfl

-- Use both conjuncts of the frozen theorem to obtain a reduction of the language to itself.
example : Cslib.CookLevin.PolyManyOneRed pluralityConstructiveControlAddingCandidatesDec
    pluralityConstructiveControlAddingCandidatesDec :=
  pluralityConstructiveControlAddingCandidates_npComplete.2 _
    pluralityConstructiveControlAddingCandidates_npComplete.1

end CSLibExtTest.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates
