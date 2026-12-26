/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeSatDecPolyManyOneRedMultipurposeFlowShopPrecedenceTotalCompletionTime
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Decision preservation for the SAT-to-flow-shop reduction -/

namespace CSLibExtTest.Complexity.NPComplete

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]
private def unsatisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

/-- A single polynomial-time map preserves accepted, rejected and truncated SAT inputs. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec (f (encodeCNF satisfiable)) = true ∧
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec (f (encodeCNF unsatisfiable)) = false ∧
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeFlowShopPrecedenceTotalCompletionTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun n => decide (n = 1), ?_⟩
    intro C hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by decide, rfl⟩
    · exact ⟨0, false, by decide, rfl⟩
  · rw [← h]
    apply Bool.eq_false_iff.mpr
    intro haccept
    obtain ⟨a, ha⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp haccept
    have forced (v : ℕ) (hv : [(v, false)] ∈ unsatisfiable) : a v = false := by
      obtain ⟨x, b, hm, he⟩ := ha _ hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact he
    obtain ⟨x, b, hm, he⟩ := ha [(0, true), (1, true)] (by simp [unsatisfiable])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Bool.false_ne_true ((forced 0 (by simp [unsatisfiable])).symm.trans he)
    · exact Bool.false_ne_true ((forced 1 (by simp [unsatisfiable])).symm.trans he)
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete
