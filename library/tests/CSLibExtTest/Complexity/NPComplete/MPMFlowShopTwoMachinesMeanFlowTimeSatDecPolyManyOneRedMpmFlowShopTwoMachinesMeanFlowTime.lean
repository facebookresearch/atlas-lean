/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeSatDecPolyManyOneRedMpmFlowShopTwoMachinesMeanFlowTime
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to two-machine multipurpose flow shop

One reduction must accept the encoding of a satisfiable formula with two clauses and reject
both a contradictory pair of clauses and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MPMFlowShopTwoMachinesMeanFlowTimeSatDecPolyManyOneRedMpmFlowShopTwoMachinesMeanFlowTime

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    mpmFlowShopTwoMachinesMeanFlowTimeDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    mpmFlowShopTwoMachinesMeanFlowTimeDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    mpmFlowShopTwoMachinesMeanFlowTimeDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmFlowShopTwoMachinesMeanFlowTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨σ, hσ⟩
    have h0 := hσ [(0, true)] (by simp)
    have h1 := hσ [(0, false)] (by simp)
    obtain ⟨i, b, hi, hv⟩ := h0
    obtain ⟨j, c, hj, hw⟩ := h1
    simp only [List.mem_singleton, Prod.mk.injEq] at hi hj
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨rfl, rfl⟩ := hj
    simp_all
  · rw [← h]
    -- The prefix announces one clause but the bit string ends before its length.
    exact satDec_of_decodeCNF_eq_none rfl

end MPMFlowShopTwoMachinesMeanFlowTimeSatDecPolyManyOneRedMpmFlowShopTwoMachinesMeanFlowTime
end CSLibExtTest.Complexity.NPComplete
