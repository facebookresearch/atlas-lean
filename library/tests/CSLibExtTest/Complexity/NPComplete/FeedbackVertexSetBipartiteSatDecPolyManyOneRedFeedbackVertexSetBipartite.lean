/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteSatDecPolyManyOneRedFeedbackVertexSetBipartite

/-! # A single polynomial map separates positive and contradictory unit clauses -/

open Cslib.CookLevin MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    feedbackVertexSetBipartiteDec (f (encodeCNF [[(7, true)]])) = true ∧
    feedbackVertexSetBipartiteDec (f (encodeCNF [[(7, true)], [(7, false)]])) = false ∧
    feedbackVertexSetBipartiteDec (f [true, true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_feedbackVertexSetBipartite
  refine ⟨f, hf, ?_⟩
  have hs (p : CNF) : encodeCNF p ∈ SATLang ↔ CNFSat p := by
    change IsSATEncoded _ ↔ _
    simp [IsSATEncoded, encodeCNF_injective.eq_iff]
  have yes : CNFSat [[(7, true)]] := by
    exact ⟨fun _ => true, by simp⟩
  have no : ¬ CNFSat [[(7, true)], [(7, false)]] := by
    simp [CNFSat]
  have bad : [true, true] ∉ SATLang := by
    rintro ⟨p, hp, _⟩
    have h := (decodeCNF_eq_some_iff _ p).mpr hp.symm
    change none = some p at h
    contradiction
  rw [← he, ← he, ← he]
  unfold satDec
  rw [ite_eq_left ((hs _).mpr yes), ite_eq_right (mt (hs _).mp no), ite_eq_right bad]
  exact ⟨rfl, rfl, rfl⟩
