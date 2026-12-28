/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to three-processor unit-time job-shop scheduling

A single polynomial-time map must preserve a satisfiable formula, an unsatisfiable formula
and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

private def yesFormula : CNF := [[(2, true)], [(2, false), (5, false)]]

private def noFormula : CNF := [[(2, true)], [(5, true)], [(2, false), (5, false)]]

-- The same map must distinguish the two formulas and reject a truncated code.
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧ threeProcessorUnitJobShopDec (f (encodeCNF yesFormula)) = true ∧
      threeProcessorUnitJobShopDec (f (encodeCNF noFormula)) = false ∧
        threeProcessorUnitJobShopDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeProcessorUnitJobShop
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun v => v == 2, fun c hc => ?_⟩
    simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨5, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₂ : v 2 = true := by simpa using hv [(2, true)] (by simp [noFormula])
    have h₅ : v 5 = true := by simpa using hv [(5, true)] (by simp [noFormula])
    have hcl : ∃ x, (x = 2 ∧ v x = false) ∨ (x = 5 ∧ v x = false) := by
      simpa using hv [(2, false), (5, false)] (by simp [noFormula])
    obtain ⟨x, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := hcl
    · simp [h₂] at hx
    · simp [h₅] at hx
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
end CSLibExtTest.Complexity.NPComplete
