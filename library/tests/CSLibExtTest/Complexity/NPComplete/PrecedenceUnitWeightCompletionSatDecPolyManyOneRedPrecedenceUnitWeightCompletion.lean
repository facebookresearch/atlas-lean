/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionSatDecPolyManyOneRedPrecedenceUnitWeightCompletion

/-!
# Tests for the SAT reduction to unit-weight precedence scheduling

A single reduction distinguishes a satisfiable formula, a contradictory formula, and
a malformed input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PrecedenceUnitWeightCompletionSatDecPolyManyOneRedPrecedenceUnitWeightCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

private def compatible : CNF := [[(0, true)], [(1, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private theorem compatible_sat : CNFSat compatible := by
  refine ⟨fun n => decide (n = 0), fun C hC => ?_⟩
  simp only [compatible, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, false, by simp, rfl⟩

private theorem contradictory_unsat : ¬ CNFSat contradictory := by
  rintro ⟨v, hv⟩
  obtain ⟨i, b, hm, he⟩ := hv [(0, true)] (by simp [contradictory])
  obtain ⟨j, c, hn, hf⟩ := hv [(0, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hn
  rw [he] at hf
  cases hf

example : ∃ reduce : List Bool → List Bool,
    precedenceUnitWeightCompletionDec (reduce (encodeCNF compatible)) = true ∧
    precedenceUnitWeightCompletionDec (reduce (encodeCNF contradictory)) = false ∧
    precedenceUnitWeightCompletionDec (reduce [true]) = false := by
  obtain ⟨reduce, _, h⟩ := satDec_polyManyOneRed_precedenceUnitWeightCompletion
  refine ⟨reduce, ?_, ?_, ?_⟩
  · rw [← h]
    exact (satDec_encodeCNF _).mpr compatible_sat
  · rw [← h, Bool.eq_false_iff]
    exact fun hs => contradictory_unsat ((satDec_encodeCNF _).mp hs)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end PrecedenceUnitWeightCompletionSatDecPolyManyOneRedPrecedenceUnitWeightCompletion
end CSLibExtTest.Complexity.NPComplete
