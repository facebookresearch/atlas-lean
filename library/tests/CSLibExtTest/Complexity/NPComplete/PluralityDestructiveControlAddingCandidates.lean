/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates

/-!
# Tests for plurality destructive control by adding candidates

Two spoilers can force a tie by taking different votes from the distinguished candidate.
A budget of one leaves at least one of those votes with the distinguished candidate.
-/

namespace CSLibExtTest.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates
open MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates
  (PluralityConstructiveControlAddingCandidatesInstance WellFormed)
open MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlDeletingCandidates
  (IsUniquePluralityWinner)

private def profile (k : ℕ) : PluralityConstructiveControlAddingCandidatesInstance :=
  (4, [0, 1], 0, [[0, 1, 2, 3], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 3, 2],
    [2, 0, 1, 3], [3, 0, 1, 2]], k)

private theorem accepts : pluralityDestructiveControlAddingCandidatesDec (bitEncode (profile 2)) =
    true := by
  simp only [pluralityDestructiveControlAddingCandidatesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, {2, 3}, by decide, by decide, ?_⟩
  · unfold WellFormed
    decide
  · unfold IsUniquePluralityWinner
    decide

private theorem rejects : pluralityDestructiveControlAddingCandidatesDec (bitEncode (profile 1)) =
    false := by
  simp only [pluralityDestructiveControlAddingCandidatesDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, E, hsub, hcard, hn⟩
  have sub : E ⊆ ({2, 3} : Finset ℕ) := hsub.trans (by decide)
  have wins : ∀ D ∈ ({2, 3} : Finset ℕ).powerset, D.card ≤ 1 →
      IsUniquePluralityWinner (profile 1).2.2.2.1 ((profile 1).2.1.toFinset ∪ D) 0 := by
    unfold IsUniquePluralityWinner
    decide
  exact hn (wins E (Finset.mem_powerset.mpr sub) hcard)

example : ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    IsPolyTime verify ∧
      (∃ w : List Bool, w.length ≤ bound.eval (bitEncode (profile 2)).length ∧
        verify (bitEncode (profile 2), w) = true) ∧
      ¬(∃ w : List Bool, w.length ≤ bound.eval (bitEncode (profile 1)).length ∧
        verify (bitEncode (profile 1), w) = true) := by
  obtain ⟨bound, verify, fast, correct⟩ := pluralityDestructiveControlAddingCandidates_npComplete.1
  refine ⟨bound, verify, fast, (correct _).mp accepts, fun h => ?_⟩
  exact Bool.false_ne_true (rejects.symm.trans ((correct _).mpr h))

open Cslib.Complexity.Karp in
example : Cslib.CookLevin.PolyManyOneRed vertexCoverDec
    pluralityDestructiveControlAddingCandidatesDec :=
  pluralityDestructiveControlAddingCandidates_npComplete.2 vertexCoverDec vertexCoverDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates
