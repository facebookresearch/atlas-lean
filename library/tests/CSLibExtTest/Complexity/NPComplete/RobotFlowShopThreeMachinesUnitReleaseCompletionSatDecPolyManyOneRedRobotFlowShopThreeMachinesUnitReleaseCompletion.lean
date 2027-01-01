/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionSatDecPolyManyOneRedRobotFlowShopThreeMachinesUnitReleaseCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Decision preservation on concrete SAT inputs -/

namespace CSLibExtTest.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

private theorem reduction_decisions :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      robotFlowShopThreeMachinesUnitReleaseCompletionDec
        (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
      robotFlowShopThreeMachinesUnitReleaseCompletionDec
        (f (encodeCNF [[(0, true)], [(0, false), (1, true)], [(1, false)]])) = false ∧
      robotFlowShopThreeMachinesUnitReleaseCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro clause hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hvx⟩ := hv [(0, true)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨y, b, hy, hvy⟩ := hv [(1, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    obtain ⟨i, b, hi, hvi⟩ := hv [(0, false), (1, true)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hvx] at hvi
      contradiction
    · rw [hvy] at hvi
      contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
