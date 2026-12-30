/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to chained flow-shop scheduling

A single reduction accepts a satisfiable formula and rejects contradictory and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobs

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitFlowShopChainsLateJobsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    unitFlowShopChainsLateJobsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    unitFlowShopChainsLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitFlowShopChainsLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨(· == 1), ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨v, b, hm, ht⟩ := ha [(0, true)] (by simp)
    have hpos : a 0 = true := by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ht
    obtain ⟨v, b, hm, ht⟩ := ha [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [hpos] at ht
    cases ht
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobs
