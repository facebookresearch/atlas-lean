/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingSatDecPolyManyOneRedMultipleChoiceBranching

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

open Cslib.CookLevin

private theorem sat_iff (x : List Bool) : satDec x = true ↔ IsSATEncoded x := by
  classical
  by_cases h : IsSATEncoded x <;> simp [satDec, SATLang, h]

example : ∃ r : List Bool → List Bool, ComplexityTheory.IsPolyTime r ∧
    multipleChoiceBranchingDec (r (encodeCNF [[(3, true), (4, false)], [(4, true)]])) = true ∧
    multipleChoiceBranchingDec (r (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    multipleChoiceBranchingDec (r [true]) = false ∧
    multipleChoiceBranchingDec (r (encodeCNF [])) = true := by
  obtain ⟨r, htime, hr⟩ := satDec_polyManyOneRed_multipleChoiceBranching
  refine ⟨r, htime, ?_, ?_, ?_, ?_⟩
  · rw [← hr, sat_iff]
    refine ⟨_, rfl, fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨3, true, by simp, rfl⟩
    · exact ⟨4, true, by simp, rfl⟩
  · rw [← hr, Bool.eq_false_iff]
    intro hsat
    obtain ⟨φ, hφ, v, hv⟩ := (sat_iff _).mp hsat
    obtain rfl := encodeCNF_injective hφ
    obtain ⟨x, b, h, h₁⟩ := hv [(3, true)] (by simp)
    obtain ⟨y, c, h', h₂⟩ := hv [(3, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    simp [h₁] at h₂
  · rw [← hr, Bool.eq_false_iff]
    intro hsat
    obtain ⟨φ, hφ, _⟩ := (sat_iff _).mp hsat
    have h : decodeCNF [true] = none := rfl
    rw [← hφ, decodeCNF_encodeCNF] at h
    contradiction
  · rw [← hr, sat_iff]
    exact ⟨[], rfl, fun _ => false, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
