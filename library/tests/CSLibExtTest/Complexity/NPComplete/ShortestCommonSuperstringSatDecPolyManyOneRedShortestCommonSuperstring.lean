/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShortestCommonSuperstringSatDecPolyManyOneRedShortestCommonSuperstring
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to shortest common superstring
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ShortestCommonSuperstringSatDecPolyManyOneRedShortestCommonSuperstring

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]
private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    shortestCommonSuperstringDec (reduce (encodeCNF satisfiable)) = true ∧
    shortestCommonSuperstringDec (reduce (encodeCNF contradictory)) = false ∧
    shortestCommonSuperstringDec (reduce []) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_shortestCommonSuperstring
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    have h : CNFSat satisfiable := by
      refine ⟨fun _ => true, ?_⟩
      intro c hc
      simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, true, by simp, rfl⟩
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, h]
  · rw [← hcorrect]
    have h : ¬ CNFSat contradictory := by
      rintro ⟨v, hv⟩
      obtain ⟨a, b, hab, ht⟩ := hv [(0, true)] (by simp [contradictory])
      obtain ⟨c, d, hcd, hf⟩ := hv [(0, false)] (by simp [contradictory])
      simp at hab hcd
      simp [hab.1, hab.2, hcd.1, hcd.2] at ht hf
      simp [ht] at hf
    simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, h]
  · rw [← hcorrect]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end ShortestCommonSuperstringSatDecPolyManyOneRedShortestCommonSuperstring
end CSLibExtTest.Complexity.NPComplete
