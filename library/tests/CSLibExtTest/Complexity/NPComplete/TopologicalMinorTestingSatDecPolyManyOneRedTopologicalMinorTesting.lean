/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TopologicalMinorTestingSatDecPolyManyOneRedTopologicalMinorTesting

open MetaMathlibExt.Complexity.NPComplete.TopologicalMinorTesting
open Cslib.CookLevin Cslib.Logic.LegacyPL

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    topologicalMinorTestingDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    topologicalMinorTestingDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    topologicalMinorTestingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_topologicalMinorTesting
  refine ⟨f, hf, ?_⟩
  have sat (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
    have he (ψ : CNF) : encodeCNF ψ = encodeCNF φ ↔ ψ = φ :=
      ⟨fun e => Option.some.inj (by simpa using congrArg decodeCNF e), by rintro rfl; rfl⟩
    unfold satDec
    split_ifs with hx
    · obtain ⟨ψ, e, hψ⟩ : IsSATEncoded (encodeCNF φ) := hx
      exact iff_of_true (by simp) ((he ψ).mp e ▸ hψ)
    · exact iff_of_false (by simp) fun hφ =>
        hx (show IsSATEncoded (encodeCNF φ) from ⟨φ, rfl, hφ⟩)
  rw [← h, ← h, ← h]
  refine ⟨(sat _).mpr ⟨fun _ => true, ?_⟩, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨v, hv⟩ := (sat _).mp ht
    have pos : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have neg : v 0 = false := by simpa using hv [(0, false)] (by simp)
    exact Bool.noConfusion (pos.symm.trans neg)
  · simp [satDec, SATLang, IsSATEncoded, encodeCNF]
