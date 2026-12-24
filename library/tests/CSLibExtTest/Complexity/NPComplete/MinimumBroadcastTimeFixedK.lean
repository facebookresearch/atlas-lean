/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

/-!
# Tests for the SAT reduction to fixed-bound broadcast

A fixed five-round reduction accepts the image of a satisfiable CNF and rejects the images
of a contradictory CNF and an input without a CNF encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedK

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

private def satisfiable : CNF := [[(0, false)], [(0, true), (1, true)]]

private def contradictory : CNF := [[(0, false)], [(0, true)]]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      minimumBroadcastTimeFixedKDec 5 (f (encodeCNF satisfiable)) = true ∧
      minimumBroadcastTimeFixedKDec 5 (f (encodeCNF contradictory)) = false ∧
      minimumBroadcastTimeFixedKDec 5 (f []) = false := by
  classical
  obtain ⟨f, htime, hf⟩ := satDec_polyManyOneRed_minimumBroadcastTimeFixedK 5 (by decide)
  refine ⟨f, htime, ?_, ?_, ?_⟩ <;> rw [← hf]
  · have h : IsSATEncoded (encodeCNF satisfiable) := by
      refine ⟨satisfiable, rfl, fun n => decide (n = 1), ?_⟩
      intro c hc
      rcases (by simpa [satisfiable] using hc : c = [(0, false)] ∨
          c = [(0, true), (1, true)]) with rfl | rfl
      · exact ⟨0, false, by simp, rfl⟩
      · exact ⟨1, true, by simp, rfl⟩
    simp [satDec, SATLang, h]
  · have hn : ¬ IsSATEncoded (encodeCNF contradictory) := by
      rintro ⟨φ, he, hs⟩
      have he' := encodeCNF_injective he
      subst φ
      obtain ⟨a, ha⟩ := hs
      have h0 := ha [(0, false)] (by simp [contradictory])
      have h1 := ha [(0, true)] (by simp [contradictory])
      obtain ⟨i, b, hb, hi⟩ := h0
      obtain ⟨j, c, hc, hj⟩ := h1
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ b = false := by simpa using hb
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ c = true := by simpa using hc
      exact Bool.false_ne_true (hi.symm.trans hj)
    simp [satDec, SATLang, hn]
  · have hn : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have h := decodeCNF_encodeCNF φ
      rw [he] at h
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at h
    simp [satDec, SATLang, hn]

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedK
