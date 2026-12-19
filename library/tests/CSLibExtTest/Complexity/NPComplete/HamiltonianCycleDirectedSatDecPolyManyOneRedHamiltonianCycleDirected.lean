/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedSatDecPolyManyOneRedHamiltonianCycleDirected

/-! # Directed Hamiltonian cycle reduction tests -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

private theorem sat_dec_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff]

private abbrev satisfiableFormula : CNF := [[(0, true)], [(1, false)]]

private theorem satisfiable_formula : CNFSat satisfiableFormula := by
  refine ⟨fun x => decide (x = 0), ?_⟩
  intro C hC
  simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, by decide⟩
  · exact ⟨1, false, by simp, by decide⟩

private abbrev contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

private theorem contradictory_formula : ¬ CNFSat contradictoryFormula := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hm, he⟩ := hv [(0, true)] (by simp [contradictoryFormula])
  obtain ⟨y, d, hn, hf⟩ := hv [(0, false)] (by simp [contradictoryFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hn
  rw [he] at hf
  contradiction

/-- A polynomial-time map preserves both satisfiable and contradictory formulas, and rejects
an incomplete SAT encoding. -/
example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    hamiltonianCycleDirectedDec (r (encodeCNF satisfiableFormula)) = true ∧
    hamiltonianCycleDirectedDec (r (encodeCNF contradictoryFormula)) = false ∧
    hamiltonianCycleDirectedDec (r [true]) = false := by
  obtain ⟨r, hr, hc⟩ := satDec_polyManyOneRed_hamiltonianCycleDirected
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [← hc]
    exact (sat_dec_encode satisfiableFormula).mpr satisfiable_formula
  · rw [← hc, Bool.eq_false_iff, ne_eq, sat_dec_encode]
    exact contradictory_formula
  · rw [← hc]
    have hd : decodeCNF [true] = none := rfl
    have hno : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, he, _⟩
      have := decodeCNF_encodeCNF φ
      rw [he, hd] at this
      contradiction
    simp [satDec, SATLang, hno]

/-- The reduction also preserves both Boolean answers for arbitrary inputs. -/
example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    (∀ x, satDec x = true ↔ hamiltonianCycleDirectedDec (r x) = true) ∧
    (∀ x, satDec x = false ↔ hamiltonianCycleDirectedDec (r x) = false) := by
  obtain ⟨r, hr, hc⟩ := satDec_polyManyOneRed_hamiltonianCycleDirected
  exact ⟨r, hr, fun x => by rw [hc x], fun x => by rw [hc x]⟩

private abbrev triangle : HamiltonianCycleDirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

example : hamiltonianCycleDirectedDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  have hf : HamiltonianCycleDirectedFeasible triangle :=
    ⟨[0, 1, 2], by decide, rfl, by decide, by decide⟩
  simp [hamiltonianCycleDirectedDec, hw, hf]

example : hamiltonianCycleDirectedDec [true] = false := by
  have hd : bitDecode (α := HamiltonianCycleDirectedInstance) [true] = none := rfl
  simp [hamiltonianCycleDirectedDec, hd]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
