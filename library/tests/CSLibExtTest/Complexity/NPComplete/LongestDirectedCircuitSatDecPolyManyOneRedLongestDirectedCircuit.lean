/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestDirectedCircuitSatDecPolyManyOneRedLongestDirectedCircuit

/-!
# Tests for the SAT reduction to LONGEST DIRECTED CIRCUIT

The reduction is polynomial-time, accepts the image of a satisfiable formula, rejects the images
of a contradictory formula and of a bit string that is not a SAT encoding, and preserves both
Boolean answers on every input. The decision problem itself accepts a directed triangle with
unit lengths and bound `3`, and rejects a malformed instance and an undecodable bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit

open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin
open Cslib.Algorithms.Lean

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

/-- A polynomial-time map sends a satisfiable formula to a yes-instance, and a contradictory
formula and an incomplete SAT encoding to no-instances. -/
example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    longestDirectedCircuitDec (r (encodeCNF satisfiableFormula)) = true ∧
    longestDirectedCircuitDec (r (encodeCNF contradictoryFormula)) = false ∧
    longestDirectedCircuitDec (r [true]) = false := by
  obtain ⟨r, hr, hc⟩ := satDec_polyManyOneRed_longestDirectedCircuit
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

/-- The reduction preserves both Boolean answers on arbitrary inputs. -/
example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    (∀ x, satDec x = true ↔ longestDirectedCircuitDec (r x) = true) ∧
    (∀ x, satDec x = false ↔ longestDirectedCircuitDec (r x) = false) := by
  obtain ⟨r, hr, hc⟩ := satDec_polyManyOneRed_longestDirectedCircuit
  exact ⟨r, hr, fun x => by rw [hc x], fun x => by rw [hc x]⟩

/-- The directed triangle `0 → 1 → 2 → 0` with unit lengths and bound `3`. -/
private abbrev triangle : LongestDirectedCircuitInstance :=
  (3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], 3)

example : longestDirectedCircuitDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  have he : ∀ u v : Fin 3, v ∈ (Graph triangle).adjacency u → (Graph triangle).Edge u v :=
    fun _ _ h => h
  have hc : TopologicalSort.DirectedCycleIn (Graph triangle) (Graph triangle).vertices
      [0, 1, 2] :=
    (TopologicalSort.directedCycleIn_iff _ _ _).mpr
      ⟨by simp, by decide,
        List.isChain_cons_cons.mpr ⟨he 0 1 (by decide),
          List.isChain_pair.mpr (he 1 2 (by decide))⟩,
        he 2 0 (by decide), fun v _ => (Graph _).vertices_complete v⟩
  have hf : LongestDirectedCircuitFeasible triangle := ⟨[0, 1, 2], hc, by decide⟩
  simp [longestDirectedCircuitDec, hw, hf]

/-- The same triangle with bound `0` is malformed, hence a no-instance. -/
example : longestDirectedCircuitDec
    (bitEncode ((3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], 0) : LongestDirectedCircuitInstance)) =
      false := by
  have hw : ¬ WellFormed ((3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], 0) :
      LongestDirectedCircuitInstance) := fun h => absurd h.2.2 (lt_irrefl 0)
  simp [longestDirectedCircuitDec, hw]

example : longestDirectedCircuitDec [true] = false := by
  have hd : bitDecode (α := LongestDirectedCircuitInstance) [true] = none := rfl
  simp [longestDirectedCircuitDec, hd]

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedCircuit
