/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeSatDecPolyManyOneRedMultiPurposeUnitJobShopChainsCompletionTime
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Decision preservation for concrete CNF inputs -/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

-- One polynomial-time map sends a two-clause satisfiable formula and a contradiction
-- to instances with different scheduling decisions.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (f (encodeCNF satisfiableFormula)) = true ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (f (encodeCNF contradictoryFormula)) =
      false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_multiPurposeUnitJobShopChainsCompletionTime
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← hf, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have forced (b : Bool) : a 0 = b := by
      have hc : [(0, b)] ∈ contradictoryFormula := by cases b <;> simp [contradictoryFormula]
      obtain ⟨x, v, h, hx⟩ := ha [(0, b)] hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact hx
    exact Bool.noConfusion ((forced true).symm.trans (forced false))

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
