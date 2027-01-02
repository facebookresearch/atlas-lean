/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionSatDecPolyManyOneRedMinimumWeightAndOrGraphSolution
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Concrete inputs for the SAT reduction to minimum weight AND/OR graph solution -/

namespace CSLibExtTest.Complexity.NPComplete
namespace MinimumWeightAndOrGraphSolutionSatDecPolyManyOneRedMinimumWeightAndOrGraphSolution

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      minimumWeightAndOrGraphSolutionDec (reduce (encodeCNF satisfiable)) = true ∧
      minimumWeightAndOrGraphSolutionDec (reduce (encodeCNF contradictory)) = false ∧
      minimumWeightAndOrGraphSolutionDec (reduce [true]) = false := by
  obtain ⟨reduce, hpoly, h⟩ := satDec_polyManyOneRed_minimumWeightAndOrGraphSolution
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 1), ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by decide, by decide⟩
    · exact ⟨0, false, by decide, by decide⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp [contradictory])
    have hf : v 0 = false := by simpa using hv [(0, false)] (by simp [contradictory])
    rw [ht] at hf
    cases hf
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MinimumWeightAndOrGraphSolutionSatDecPolyManyOneRedMinimumWeightAndOrGraphSolution
end CSLibExtTest.Complexity.NPComplete
