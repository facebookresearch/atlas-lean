/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionSatDecPolyManyOneRedTwoMachineUnitNoWaitJobShopWeightedCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Acceptance and rejection under the reduction to weighted job-shop scheduling -/

namespace CSLibExtTest.Complexity.NPComplete

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def yesFormula : CNF := [[(0, true), (1, false)], [(1, true)]]

private def noFormula : CNF := [[(0, true)], [(0, false)]]

example :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      twoMachineUnitNoWaitJobShopWeightedCompletionDec (f (encodeCNF yesFormula)) = true ∧
      twoMachineUnitNoWaitJobShopWeightedCompletionDec (f (encodeCNF noFormula)) = false ∧
      twoMachineUnitNoWaitJobShopWeightedCompletionDec (f [true, true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    apply (satDec_encodeCNF _).2
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨a, ha⟩ := (satDec_encodeCNF _).mp hsat
    obtain ⟨p, bp, hp, hs⟩ := ha [(0, true)] (by simp [noFormula])
    obtain ⟨q, bq, hq, ht⟩ := ha [(0, false)] (by simp [noFormula])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hq)
    rw [hs] at ht
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete
