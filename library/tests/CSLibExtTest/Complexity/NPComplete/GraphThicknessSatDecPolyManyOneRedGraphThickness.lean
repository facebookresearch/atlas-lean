/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Testing the SAT reduction to GRAPH THICKNESS

One polynomial-time map sends a satisfiable formula with a two-literal clause to a yes-instance,
and contradictory unit clauses and an undecodable bit string to no-instances. With the
NP-hardness of SAT, GRAPH THICKNESS is NP-hard.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.GraphThickness

private theorem satDec_true_iff (x : List Bool) :
    satDec x = true ↔ ∃ φ, decodeCNF x = some φ ∧ CNFSat φ := by
  have h : satDec x = true ↔ IsSATEncoded x := by
    by_cases hx : x ∈ SATLang <;> simp_all [satDec, SATLang]
  rw [h, IsSATEncoded]
  refine exists_congr fun φ => ?_
  rw [decodeCNF_eq_some_iff, eq_comm]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    graphThicknessDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    graphThicknessDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    graphThicknessDec (f [true, true]) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_graphThickness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, satDec_true_iff]
    exact ⟨_, decodeCNF_encodeCNF _, fun _ => true, by simp⟩
  · rw [← eq, ← Bool.not_eq_true, satDec_true_iff]
    simp [decodeCNF_encodeCNF, CNFSat]
  · rw [← eq, ← Bool.not_eq_true, satDec_true_iff, show decodeCNF [true, true] = none by rfl]
    simp

-- GRAPH THICKNESS is NP-hard: every language in NP reduces to SAT, and SAT reduces to it.
example : Cslib.Complexity.NPHard graphThicknessDec := fun A hA =>
  Cslib.Complexity.PolyManyOneRed.trans (Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_graphThickness

end CSLibExtTest.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness
