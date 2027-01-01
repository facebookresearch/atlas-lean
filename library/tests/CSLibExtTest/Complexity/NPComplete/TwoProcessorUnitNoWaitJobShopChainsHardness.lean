/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsHardness

/-!
# Answers of the reduction from SAT to two-processor unit-time no-wait job shops with chains

One polynomial-time map sends a satisfiable formula to a yes-instance, and a contradiction and
every bit string that encodes no formula to no-instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

open Cslib.CookLevin

private theorem satDec_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  have h : encodeCNF φ ∈ SATLang ↔ CNFSat φ := by
    refine ⟨?_, fun h => ⟨φ, rfl, h⟩⟩
    rintro ⟨ψ, hψ, h⟩
    obtain rfl : ψ = φ := by simpa using congrArg decodeCNF hψ
    exact h
  simp [satDec, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorUnitNoWaitJobShopChainsDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    twoProcessorUnitNoWaitJobShopChainsDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → twoProcessorUnitNoWaitJobShopChainsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChains
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encode]
    exact ⟨fun i => decide (i = 1), by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encode]
    rintro ⟨v, hv⟩
    simp_all
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, rfl, -⟩
    simp at hx

open TwoProcessorUnitJobShopChains
  (twoProcessorUnitJobShopChainsDec satDec_polyManyOneRed_twoProcessorUnitJobShopChains)

-- The reduction to the job shop that allows waiting gives the same answers.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorUnitJobShopChainsDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    twoProcessorUnitJobShopChainsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → twoProcessorUnitJobShopChainsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitJobShopChains
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encode]
    exact ⟨fun i => decide (i = 1), by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encode]
    rintro ⟨v, hv⟩
    simp_all
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, rfl, -⟩
    simp at hx

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains
