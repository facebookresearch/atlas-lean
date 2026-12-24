/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexSatDecPolyManyOneRedFeedbackVertexSetStarConvex

/-!
# Testing SAT reduction on compatible and contradictory unit clauses
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    feedbackVertexSetStarConvexDec (f (encodeCNF [[(2, true)], [(5, false)]])) = true ∧
    feedbackVertexSetStarConvexDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    feedbackVertexSetStarConvexDec (f []) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_feedbackVertexSetStarConvex
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec, ite_eq_left]
    exact ⟨_, rfl, fun x => decide (x = 2), by simp⟩
  · rw [← correct, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simp at hv
  · rw [← correct, satDec, ite_eq_right]
    rintro ⟨φ, he, _⟩
    have : decodeCNF [] = some φ := (decodeCNF_eq_some_iff _ _).mpr he.symm
    contradiction
