/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SideChainPositioningSatDecPolyManyOneRedSideChainPositioning
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete
namespace SideChainPositioningSatDecPolyManyOneRedSideChainPositioning

open Cslib.CookLevin MetaMathlibExt
open MetaMathlibExt.Complexity.NPComplete.SideChainPositioning
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

private def satisfiable : CNF := [[(4, true), (9, true)], [(4, false)]]
private def contradictory : CNF := satisfiable ++ [[(9, false)]]

example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    sideChainPositioningDec (f (encodeCNF satisfiable)) = true ∧
    sideChainPositioningDec (f (encodeCNF contradictory)) = false ∧
    sideChainPositioningDec (f [true]) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_sideChainPositioning
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun n => decide (n = 9), ?_⟩
    intro clause hclause
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hclause
    rcases hclause with rfl | rfl
    · exact ⟨9, true, by simp, by decide⟩
    · exact ⟨4, false, by simp, by decide⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have h₄ := ha [(4, false)] (by simp [contradictory, satisfiable])
    have h₉ := ha [(9, false)] (by simp [contradictory])
    have h₄₉ := ha [(4, true), (9, true)] (by simp [contradictory, satisfiable])
    simp at h₄ h₉ h₄₉
    obtain ⟨x, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := h₄₉
    · simp [h₄] at hx
    · simp [h₉] at hx
  · rw [← h]
    have hbad : [true] ∉ SATLang := by
      rintro ⟨φ, henc, -⟩
      have hdec := decodeCNF_encodeCNF φ
      rw [henc] at hdec
      have htruncated : decodeCNF [true] = none := rfl
      simp [htruncated] at hdec
    simp [satDec, hbad]

end SideChainPositioningSatDecPolyManyOneRedSideChainPositioning
end CSLibExtTest.Complexity.NPComplete
