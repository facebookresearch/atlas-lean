/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MostProbableExplanationSatDecPolyManyOneRedMostProbableExplanation
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction to MOST PROBABLE EXPLANATION

The same polynomial-time map preserves acceptance of a satisfiable formula and rejection of
both contradictory clauses and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MostProbableExplanationSatDecPolyManyOneRedMostProbableExplanation

open MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

private def satisfiable : CNF := [[(2, true), (3, false)], [(2, false)]]

private def contradictory : CNF := [[(2, true)], [(2, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mostProbableExplanationDec (f (encodeCNF satisfiable)) = true ∧
    mostProbableExplanationDec (f (encodeCNF contradictory)) = false ∧
    mostProbableExplanationDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mostProbableExplanation
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact ⟨3, false, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht : v 2 = true := by simpa using hv [(2, true)] (by simp [contradictory])
    have hf : v 2 = false := by simpa using hv [(2, false)] (by simp [contradictory])
    simp [ht] at hf
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MostProbableExplanationSatDecPolyManyOneRedMostProbableExplanation
end CSLibExtTest.Complexity.NPComplete
