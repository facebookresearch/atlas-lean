/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteSatDecPolyManyOneRedFeedbackVertexSetPerfectEliminationBipartite

import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The reduction preserves satisfiable, contradictory and malformed SAT inputs -/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteSatDecPolyManyOneRedFeedbackVertexSetPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def yesFormula : CNF := [[(0, true)], [(0, false), (1, true)]]

private def noFormula : CNF := [[(0, true)], [(0, false)]]

private theorem yes_sat : CNFSat yesFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro C hC
  simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem no_unsat : ¬ CNFSat noFormula := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hm, hx⟩ := hv [(0, true)] (by simp [noFormula])
  obtain ⟨y, c, hn, hy⟩ := hv [(0, false)] (by simp [noFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hn
  exact Bool.noConfusion (hx.symm.trans hy)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetPerfectEliminationBipartiteDec (f (encodeCNF yesFormula)) = true ∧
    feedbackVertexSetPerfectEliminationBipartiteDec (f (encodeCNF noFormula)) = false ∧
    feedbackVertexSetPerfectEliminationBipartiteDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackVertexSetPerfectEliminationBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    exact (satDec_encodeCNF yesFormula).2 yes_sat
  · rw [← h, Bool.eq_false_iff]
    intro hs
    exact no_unsat ((satDec_encodeCNF noFormula).1 hs)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteSatDecPolyManyOneRedFeedbackVertexSetPerfectEliminationBipartite
