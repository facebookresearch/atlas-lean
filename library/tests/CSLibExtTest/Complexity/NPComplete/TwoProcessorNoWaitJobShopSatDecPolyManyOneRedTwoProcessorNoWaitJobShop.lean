/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopSatDecPolyManyOneRedTwoProcessorNoWaitJobShop
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to two-processor no-wait job-shop scheduling -/

namespace CSLibExtTest.Complexity.NPComplete
namespace TwoProcessorNoWaitJobShopSatDecPolyManyOneRedTwoProcessorNoWaitJobShop

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

private def satisfiable : CNF := [[(1, true), (2, true)], [(1, false)]]

private def unsatisfiable : CNF := satisfiable ++ [[(2, false)]]

private theorem satisfiable_yes : CNFSat satisfiable := by
  refine ⟨fun x => x == 2, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨2, true, by decide, rfl⟩
  · exact ⟨1, false, by decide, rfl⟩

private theorem unsatisfiable_no : ¬ CNFSat unsatisfiable := by
  rintro ⟨v, hv⟩
  have unit (x : ℕ) (hx : [(x, false)] ∈ unsatisfiable) : v x = false := by
    obtain ⟨y, b, hm, hy⟩ := hv _ hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    exact hy
  obtain ⟨x, b, hm, hx⟩ := hv [(1, true), (2, true)] (by decide)
  rcases List.mem_cons.mp hm with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [unit 1 (by decide)] at hx
    contradiction
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rw [unit 2 (by decide)] at hx
    contradiction

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorNoWaitJobShopDec (f (encodeCNF satisfiable)) = true ∧
    twoProcessorNoWaitJobShopDec (f (encodeCNF unsatisfiable)) = false ∧
    twoProcessorNoWaitJobShopDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorNoWaitJobShop
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact satisfiable_yes
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact unsatisfiable_no
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end TwoProcessorNoWaitJobShopSatDecPolyManyOneRedTwoProcessorNoWaitJobShop
end CSLibExtTest.Complexity.NPComplete
