/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTournamentsVertexCoverDecPolyManyOneRedFeedbackVertexSetTournaments
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import Mathlib.Tactic.FinCases

namespace CSLibExtTest.Complexity.NPComplete
namespace FeedbackVertexSetTournamentsVertexCoverDecPolyManyOneRedFeedbackVertexSetTournaments

open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTournaments

-- A triangle needs two vertices in a cover. The same reduction must accept the first encoding
-- and reject the second.
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
    feedbackVertexSetTournamentsDec (reduce (encodeKG 2 3 [true, true, true])) = true ∧
    feedbackVertexSetTournamentsDec (reduce (encodeKG 1 3 [true, true, true])) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ :=
    vertexCoverDec_polyManyOneRed_feedbackVertexSetTournaments
  refine ⟨reduce, hpoly, (hcorrect _).symm.trans ?_, (hcorrect _).symm.trans ?_⟩
  · rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    refine ⟨rfl, {0, 1}, by decide, ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | (left; decide) | (right; decide) | exact (huv.1 rfl).elim
  · rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨_, s, hs, hcover⟩
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hs
    fin_cases w
    · have h := @hcover 1 2 ⟨by decide, rfl⟩
      simp at h
    · have h := @hcover 0 2 ⟨by decide, rfl⟩
      simp at h
    · have h := @hcover 0 1 ⟨by decide, rfl⟩
      simp at h

end FeedbackVertexSetTournamentsVertexCoverDecPolyManyOneRedFeedbackVertexSetTournaments
end CSLibExtTest.Complexity.NPComplete
