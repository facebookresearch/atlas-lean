/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessSatDecPolyManyOneRedRobotFlowShopThreeMachinesEqualLateness

/-!
# Tests for the SAT reduction to the three-machine robot flow shop

The same polynomial-time map distinguishes satisfiable, contradictory, and truncated inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  RobotFlowShopThreeMachinesEqualLatenessSatDecPolyManyOneRedRobotFlowShopThreeMachinesEqualLateness

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness

private def satisfiable : CNF := [[(2, true), (5, false)], [(2, false), (5, true)]]

private def contradictory : CNF := [[(2, true)], [(2, false)]]

private theorem satisfiable_accepts : satDec (encodeCNF satisfiable) = true := by
  classical
  have h : encodeCNF satisfiable ∈ SATLang := by
    refine ⟨satisfiable, rfl, fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨5, true, by simp, rfl⟩
  simp [satDec, h]

private theorem contradictory_rejects : satDec (encodeCNF contradictory) = false := by
  classical
  have h : encodeCNF contradictory ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    have hφ := encodeCNF_injective he
    subst φ
    have ht := hv [(2, true)] (by simp [contradictory])
    have hf := hv [(2, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
    rw [ht] at hf
    contradiction
  simp [satDec, h]

private theorem truncated_rejects : satDec [true] = false := by
  classical
  have h : [true] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have valid := decodeCNF_encodeCNF φ
    rw [he] at valid
    have invalid : decodeCNF [true] = none := by decide
    rw [invalid] at valid
    contradiction
  simp [satDec, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopThreeMachinesEqualLatenessDec (f (encodeCNF satisfiable)) = true ∧
    robotFlowShopThreeMachinesEqualLatenessDec (f (encodeCNF contradictory)) = false ∧
    robotFlowShopThreeMachinesEqualLatenessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualLateness
  exact ⟨f, hf, (h _).symm.trans satisfiable_accepts, (h _).symm.trans contradictory_rejects,
    (h _).symm.trans truncated_rejects⟩

end
  RobotFlowShopThreeMachinesEqualLatenessSatDecPolyManyOneRedRobotFlowShopThreeMachinesEqualLateness
end CSLibExtTest.Complexity.NPComplete
