/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RuralPostman

/-! Tests for the polynomial-time reduction from SAT to RURAL POSTMAN. -/

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory

private theorem sat_true (φ : Cslib.Logic.LegacyPL.CNF)
    (h : Cslib.Logic.LegacyPL.CNFSat φ) : satDec (encodeCNF φ) = true := by
  unfold satDec
  exact ite_eq_left ⟨φ, rfl, h⟩

private theorem sat_false (φ : Cslib.Logic.LegacyPL.CNF)
    (h : ¬ Cslib.Logic.LegacyPL.CNFSat φ) : satDec (encodeCNF φ) = false := by
  unfold satDec
  apply ite_eq_right
  rintro ⟨ψ, he, hs⟩
  exact h (encodeCNF_injective he ▸ hs)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ruralPostmanDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    ruralPostmanDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ruralPostmanDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_ruralPostman
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    apply sat_true
    refine ⟨fun x => x == 0, ?_⟩
    intro C hC
    simp only [List.mem_cons] at hC
    rcases hC with rfl | rfl | h
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
    · simp at h
  · rw [← h]
    apply sat_false
    rintro ⟨v, hv⟩
    obtain ⟨a, p, ha, hp⟩ := hv [(0, true)] (by simp)
    obtain ⟨b, q, hb, hq⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hb
    rw [hp] at hq
    contradiction
  · rw [← h]
    unfold satDec
    apply ite_eq_right
    rintro ⟨φ, hφ, _⟩
    have he := decodeCNF_encodeCNF φ
    rw [hφ] at he
    change none = some φ at he
    contradiction

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
