/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open Cslib.CookLevin

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]

private def unsatisfiable : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    sequencingWithDeadlinesAndChangeoverCostsDec (f (encodeCNF satisfiable)) = true ∧
    sequencingWithDeadlinesAndChangeoverCostsDec (f (encodeCNF unsatisfiable)) = false ∧
    sequencingWithDeadlinesAndChangeoverCostsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_sequencingWithDeadlinesAndChangeoverCosts
  have hs : CNFSat satisfiable := by
    refine ⟨fun _ => false, ?_⟩
    intro c hc
    simp [satisfiable] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  have hu : ¬ CNFSat unsatisfiable := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, he⟩ := hv [(0, true)] (by simp [unsatisfiable])
    obtain ⟨y, c, hn, he'⟩ := hv [(0, false)] (by simp [unsatisfiable])
    simp at hm hn
    grind
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    have ha : IsSATEncoded (encodeCNF satisfiable) := ⟨satisfiable, rfl, hs⟩
    simp [satDec, SATLang, ha]
  · rw [← h]
    have ha : ¬ IsSATEncoded (encodeCNF unsatisfiable) := by
      rintro ⟨φ, hφ, hsat⟩
      exact hu (encodeCNF_injective hφ ▸ hsat)
    simp [satDec, SATLang, ha]
  · rw [← h]
    have ha : ¬ IsSATEncoded [] := by
      rintro ⟨φ, hφ, -⟩
      have hlen := encodeCNF_length φ
      rw [hφ, List.length_nil] at hlen
      omega
    simp [satDec, SATLang, ha]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
