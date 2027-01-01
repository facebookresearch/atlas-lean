/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesSatDecPolyManyOneRedTwoMachineFlowShopTwoDelayValues

/-!
# Tests for the reduction to two-machine flow shop with two delays
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

private theorem satDec_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  change (if IsSATEncoded (encodeCNF φ) then true else false) = true ↔ _
  have h : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ :=
    ⟨fun ⟨ψ, he, hs⟩ => encodeCNF_injective he ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩
  rw [← h]
  by_cases hs : IsSATEncoded (encodeCNF φ) <;> simp [hs]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    twoMachineFlowShopTwoDelayValuesDec (reduce (encodeCNF [[(0, true)]])) = true ∧
    twoMachineFlowShopTwoDelayValuesDec
      (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    twoMachineFlowShopTwoDelayValuesDec (reduce []) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_twoMachineFlowShopTwoDelayValues
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact (satDec_encode _).mpr ⟨fun _ => true, by simp⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, satDec_encode]
    rintro ⟨v, hv⟩
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have hf : v 0 = false := by simpa using hv [(0, false)] (by simp)
    simp [ht] at hf
  · rw [← hcorrect]
    have h : ¬ IsSATEncoded [] := by
      rintro ⟨φ, hφ, _⟩
      have he := encodeCNF_length φ
      rw [hφ] at he
      simp only [List.length_nil] at he
      omega
    simp [satDec, SATLang, h]
