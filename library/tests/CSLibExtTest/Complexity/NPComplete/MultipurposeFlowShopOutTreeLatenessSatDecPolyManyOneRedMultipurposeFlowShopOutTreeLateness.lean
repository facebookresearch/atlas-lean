/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessSatDecPolyManyOneRedMultipurposeFlowShopOutTreeLateness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same map handles a tautology, an empty conjunction, an empty clause and an invalid code.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multipurposeFlowShopOutTreeLatenessDec (f (encodeCNF [[(7, true), (7, false)]])) = true ∧
    multipurposeFlowShopOutTreeLatenessDec (f (encodeCNF [])) = true ∧
    multipurposeFlowShopOutTreeLatenessDec (f (encodeCNF [[]])) = false ∧
    multipurposeFlowShopOutTreeLatenessDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_multipurposeFlowShopOutTreeLateness
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

/-- A decoded output has a nonempty machine pool, no restriction on machine choice,
nonnegative due dates, and zero lateness bound. In particular it cannot have two stages. -/
example {x : List Bool} {i : MultipurposeFlowShopOutTreeLatenessInstance} (h : OneStageOutput x)
    (hi : BitstringEncoding.bitDecode x = some i) :
    0 < i.1 ∧ i.2.1 = [List.range i.1] ∧ (∀ d ∈ i.2.2.1, d.2 = 0) ∧ i.2.2.2.2 = (0, 0) := by
  rcases h with rfl | ⟨m, dates, arcs, hm, hd, -, rfl⟩
  · contradiction
  rw [BitstringEncoding.bitDecode_bitEncode, Option.some.injEq] at hi
  subst i
  exact ⟨hm, rfl, hd, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
