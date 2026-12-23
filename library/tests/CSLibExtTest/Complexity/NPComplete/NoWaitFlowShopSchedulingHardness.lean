/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to no-wait flow-shop scheduling
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

open Cslib.CookLevin

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    noWaitFlowShopSchedulingDec (reduce (encodeCNF [[(1, true)], [(1, true), (2, false)]])) =
      true ∧
    noWaitFlowShopSchedulingDec (reduce (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    noWaitFlowShopSchedulingDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := satDec_polyManyOneRed_noWaitFlowShopScheduling
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    classical
    rw [Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> exact ⟨1, true, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(1, true)] (by simp)
    obtain ⟨y, c, hy, hc⟩ := hv [(1, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    rw [hb] at hc
    cases hc
  · rw [← hcorrect]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
