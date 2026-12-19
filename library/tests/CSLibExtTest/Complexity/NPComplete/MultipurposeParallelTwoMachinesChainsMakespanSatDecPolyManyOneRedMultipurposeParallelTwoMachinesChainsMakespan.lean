/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanSatDecPolyManyOneRedMultipurposeParallelTwoMachinesChainsMakespan

/-! # Tests for the two-machine chains makespan reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

open Cslib.CookLevin

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(0, false)]]

private def unsatisfiableFormula : CNF := [[(0, true)], [(0, false)]]

example :
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
      multipurposeParallelTwoMachinesChainsMakespanDec (f (encodeCNF satisfiableFormula)) = true ∧
      multipurposeParallelTwoMachinesChainsMakespanDec (f (encodeCNF unsatisfiableFormula)) = false ∧
      multipurposeParallelTwoMachinesChainsMakespanDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    have hs : IsSATEncoded (encodeCNF satisfiableFormula) := by
      refine ⟨satisfiableFormula, rfl, fun _ => false, ?_⟩
      intro C hC
      simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact ⟨1, false, by decide, rfl⟩
      · exact ⟨0, false, by decide, rfl⟩
    simp [satDec, SATLang, hs]
  · rw [← h]
    have hs : ¬ IsSATEncoded (encodeCNF unsatisfiableFormula) := by
      rintro ⟨φ, hφ, hsat⟩
      have he := encodeCNF_injective hφ
      subst φ
      obtain ⟨v, hv⟩ := hsat
      obtain ⟨x, b, hmem, hval⟩ := hv [(0, true)] (by simp [unsatisfiableFormula])
      obtain ⟨y, c, hmem', hval'⟩ := hv [(0, false)] (by simp [unsatisfiableFormula])
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem hmem'
      obtain ⟨rfl, rfl⟩ := hmem
      obtain ⟨rfl, rfl⟩ := hmem'
      simp_all
    simp [satDec, SATLang, hs]
  · rw [← h]
    have hs : ¬ IsSATEncoded [] := by
      rintro ⟨φ, hφ, _⟩
      have hh := decodeCNF_encodeCNF φ
      rw [hφ] at hh
      change none = some φ at hh
      cases hh
    simp [satDec, SATLang, hs]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan
