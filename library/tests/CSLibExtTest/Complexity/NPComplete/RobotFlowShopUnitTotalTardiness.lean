/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# A satisfiable pair of clauses and a contradictory pair

One polynomial-time map takes these formulas to opposite scheduling decisions.
-/

namespace CSLibExtTest.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopUnitTotalTardinessDec (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    robotFlowShopUnitTotalTardinessDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_robotFlowShopUnitTotalTardiness
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have forced (b : Bool) : v 1 = b := by
      obtain ⟨i, a, ha, hi⟩ := hv [(1, b)] (by cases b <;> simp)
      have h : (i, a) = (1, b) := List.mem_singleton.mp ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hi
    exact Bool.noConfusion ((forced true).symm.trans (forced false))

end CSLibExtTest.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
