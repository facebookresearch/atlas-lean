/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsSatDecPolyManyOneRedMinimumTestSetUnions

/-!
# Tests for the SAT reduction to minimum test set with unions

The same polynomial-time reduction accepts a satisfiable two-variable formula, rejects a
contradictory formula with nonempty clauses, and rejects a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MinimumTestSetUnionsSatDecPolyManyOneRedMinimumTestSetUnions

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minimumTestSetUnionsDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    minimumTestSetUnionsDec
      (f (encodeCNF [[(0, true)], [(0, false)], [(1, true), (2, false)]])) = false ∧
    minimumTestSetUnionsDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_minimumTestSetUnions
  have encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff]
  have yes : CNFSat [[(0, true), (1, false)], [(1, true)]] := by
    refine ⟨fun _ => true, ?_⟩
    simp
  have no : ¬CNFSat [[(0, true)], [(0, false)], [(1, true), (2, false)]] := by
    simp [CNFSat]
    intro assignment htrue hfalse
    cases htrue.symm.trans hfalse
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact (encoded _).mpr yes
  · rw [← hcorrect, Bool.eq_false_iff]
    exact fun h => no ((encoded _).mp h)
  · rw [← hcorrect]
    have bad : ¬IsSATEncoded [true] := by
      rintro ⟨φ, he, _⟩
      have hd := congrArg decodeCNF he
      rw [decodeCNF_encodeCNF] at hd
      change some φ = none at hd
      contradiction
    simp [satDec, SATLang, bad]

end MinimumTestSetUnionsSatDecPolyManyOneRedMinimumTestSetUnions
end CSLibExtTest.Complexity.NPComplete
