/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationSatDecPolyManyOneRedSecondOrderCopelandManipulation
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to second-order Copeland manipulation

One polynomial-time reduction maps two consistent unit clauses to a yes-instance.
It maps contradictory unit clauses and the empty bit string to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace SecondOrderCopelandManipulationSatDecPolyManyOneRedSecondOrderCopelandManipulation

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    secondOrderCopelandManipulationDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    secondOrderCopelandManipulationDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    secondOrderCopelandManipulationDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_secondOrderCopelandManipulation
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun n => n == 0, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hxb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hyc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    rcases hx with ⟨rfl, rfl⟩
    rcases hy with ⟨rfl, rfl⟩
    simp [hxb] at hyc
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end SecondOrderCopelandManipulationSatDecPolyManyOneRedSecondOrderCopelandManipulation
end CSLibExtTest.Complexity.NPComplete
