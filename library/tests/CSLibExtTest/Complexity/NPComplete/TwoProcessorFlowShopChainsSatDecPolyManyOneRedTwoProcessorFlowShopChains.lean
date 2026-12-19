/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsSatDecPolyManyOneRedTwoProcessorFlowShopChains

/-!
# Testing both answers of the SAT reduction
-/

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

private theorem answer (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  have hmem : encodeCNF φ ∈ SATLang ↔ CNFSat φ := by
    constructor
    · rintro ⟨ψ, he, hψ⟩
      have h := congrArg decodeCNF he
      simp only [decodeCNF_encodeCNF, Option.some.injEq] at h
      exact h ▸ hψ
    · exact fun h => ⟨φ, rfl, h⟩
  simp [satDec, hmem]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorFlowShopChainsDec (f (encodeCNF [[(3, true)], [(4, false)]])) = true ∧
    twoProcessorFlowShopChainsDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    twoProcessorFlowShopChainsDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_twoProcessorFlowShopChains
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, answer]
    exact ⟨fun n => decide (n = 3), by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, answer]
    rintro ⟨v, hv⟩
    have ht : v 3 = true := by simpa using hv [(3, true)] (by simp)
    have hf' : v 3 = false := by simpa using hv [(3, false)] (by simp)
    simp [ht] at hf'
  · rw [← he]
    have hn : [] ∉ SATLang := by
      rintro ⟨φ, h, _⟩
      have := congrArg List.length h
      rw [encodeCNF_length] at this
      simp at this
    simp [satDec, hn]
