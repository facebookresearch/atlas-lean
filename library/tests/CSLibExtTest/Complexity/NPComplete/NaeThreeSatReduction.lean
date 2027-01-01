/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NaeThreeSatReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# NOT-ALL-EQUAL 3-SAT: reduction and NP-completeness

The same reduction must distinguish an empty conjunction from a conjunction containing an empty
clause, and must reject a bit string that does not encode any formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.NaeThreeSatReduction

open Cslib.CookLevin Cslib.Complexity Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

example : NPComplete naeThreeSatDec :=
  NPComplete.mk naeThreeSat_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_naeThreeSat)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    naeThreeSatDec (f (encodeCNF [])) = true ∧
    naeThreeSatDec (f (encodeCNF [[]])) = false ∧ naeThreeSatDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_naeThreeSat
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  have invalid (φ : CNF) : encodeCNF φ ≠ [] := by simp [encodeCNF]
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, CNFSat, invalid]

-- A repeated negative literal is satisfiable. Two unit clauses of opposite polarity are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    naeThreeSatDec (f (encodeCNF [[(0, false), (0, false), (0, false)]])) = true ∧
    naeThreeSatDec (f (encodeCNF [[(0, false)], [(0, true)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_naeThreeSat
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he]
  have yes : CNFSat [[(0, false), (0, false), (0, false)]] := ⟨fun _ => false, by simp⟩
  have no : ¬ CNFSat [[(0, false)], [(0, true)]] := by simp [CNFSat]
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, yes, no]

end CSLibExtTest.Complexity.NPComplete.NaeThreeSatReduction
