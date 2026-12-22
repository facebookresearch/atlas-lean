/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphMinorTestingSatDecPolyManyOneRedGraphMinorTesting
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]
private def unsatisfiable : CNF := [[(0, true)], [(0, false)]]
private def withEmptyClause : CNF := [[], [(0, true)]]

/-- A single polynomial-time witness preserves acceptance, rejection and malformed inputs. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    graphMinorTestingDec (f (encodeCNF satisfiable)) = true ∧
    graphMinorTestingDec (f (encodeCNF unsatisfiable)) = false ∧
    graphMinorTestingDec (f (encodeCNF withEmptyClause)) = false ∧
    graphMinorTestingDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphMinorTesting
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro clause hclause
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hclause
    rcases hclause with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hxb, ht⟩ := hv [(0, true)] (by simp [unsatisfiable])
    obtain ⟨y, c, hyc, hf'⟩ := hv [(0, false)] (by simp [unsatisfiable])
    simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
    obtain ⟨rfl, rfl⟩ := hxb
    obtain ⟨rfl, rfl⟩ := hyc
    rw [ht] at hf'
    cases hf'
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, _⟩ := hv [] (by simp [withEmptyClause])
    simp at hm
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting
