/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingSatDecPolyManyOneRedThreeProcessorOneResourceScheduling

/-!
# Tests for the reduction to three-processor resource-constrained scheduling

The same reduction maps a satisfiable formula to a feasible schedule instance. The scheduling
decision rejects the images of an unsatisfiable formula and an undecodable SAT input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ThreeProcessorOneResourceSchedulingSatDecPolyManyOneRedThreeProcessorOneResourceScheduling

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling

private def satisfiable : CNF :=
  [[(2, true), (5, true)], [(2, false), (5, false)]]

private def unsatisfiable : CNF :=
  [[(2, true), (5, true)], [(2, false), (5, true)],
   [(2, true), (5, false)], [(2, false), (5, false)]]

private theorem satisfies : CNFSat satisfiable := by
  refine ⟨fun v => v == 2, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨2, true, by simp, rfl⟩
  · exact ⟨5, false, by simp, rfl⟩

private theorem contradicts : ¬ CNFSat unsatisfiable := by
  rintro ⟨v, hv⟩
  have hm : [(2, !v 2), (5, !v 5)] ∈ unsatisfiable := by
    cases v 2 <;> cases v 5 <;> simp [unsatisfiable, *]
  obtain ⟨a, b, hab, h⟩ := hv _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h

private theorem rejects_empty : satDec [] = false := by
  classical
  have hn : ¬ ([] : List Bool) ∈ SATLang := by
    rintro ⟨φ, he, _⟩
    have h := congrArg List.length he
    rw [encodeCNF_length] at h
    simp at h
  simp [satDec, hn]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      threeProcessorOneResourceSchedulingDec (f (encodeCNF satisfiable)) = true ∧
      threeProcessorOneResourceSchedulingDec (f (encodeCNF unsatisfiable)) = false ∧
      threeProcessorOneResourceSchedulingDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorOneResourceScheduling
  have good : encodeCNF satisfiable ∈ SATLang := ⟨satisfiable, rfl, satisfies⟩
  have bad : ¬ encodeCNF unsatisfiable ∈ SATLang := by
    rintro ⟨φ, hφ, hs⟩
    exact contradicts (encodeCNF_injective hφ ▸ hs)
  exact ⟨f, hf, (h _).symm.trans (by simp [satDec, good]),
    (h _).symm.trans (by simp [satDec, bad]), (h _).symm.trans rejects_empty⟩

end ThreeProcessorOneResourceSchedulingSatDecPolyManyOneRedThreeProcessorOneResourceScheduling

end CSLibExtTest.Complexity.NPComplete
