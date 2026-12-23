/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportSatDecPolyManyOneRedRobotFlowShopConstantTransport
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for constant-time robot transport

A single reduction handles a satisfiable formula, a formula with contradictory
unit clauses, and malformed input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace RobotFlowShopConstantTransportSatDecPolyManyOneRedRobotFlowShopConstantTransport

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

private def yesFormula : CNF := [[(1, true)], [(2, false)]]

private def noFormula : CNF := [[(1, true)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopConstantTransportDec (f (encodeCNF yesFormula)) = true ∧
    robotFlowShopConstantTransportDec (f (encodeCNF noFormula)) = false ∧
    robotFlowShopConstantTransportDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopConstantTransport
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), ?_⟩
    intro c hc
    simp only [yesFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, by decide⟩
    · exact ⟨2, false, by simp, by decide⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨i, p, hip, hi⟩ := ha [(1, true)] (by simp [noFormula])
    obtain ⟨j, q, hjq, hj⟩ := ha [(1, false)] (by simp [noFormula])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hip)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hjq)
    exact Bool.noConfusion (hi.symm.trans hj)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end RobotFlowShopConstantTransportSatDecPolyManyOneRedRobotFlowShopConstantTransport
end CSLibExtTest.Complexity.NPComplete
