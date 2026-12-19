/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesSatDecPolyManyOneRedMpmFlowShopThreeMachines

/-!
# Decision tests for the SAT reduction to three-machine multi-purpose flow shop
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

private def compatible : CNF := [[(1, true), (2, false)], [(2, true)]]

private def conflicting : CNF := [[(1, true)], [(1, false)]]

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    mpmFlowShopThreeMachinesDec (f (encodeCNF compatible)) = true ∧
    mpmFlowShopThreeMachinesDec (f (encodeCNF conflicting)) = false ∧
    mpmFlowShopThreeMachinesDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_mpmFlowShopThreeMachines
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec]
    apply ite_eq_left
    refine ⟨compatible, rfl, fun _ => true, ?_⟩
    simp only [compatible, List.mem_cons, List.not_mem_nil, or_false]
    rintro C (rfl | rfl)
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨2, true, by simp, rfl⟩
  · rw [← he, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := encodeCNF_injective hφ
    have hp := hv [(1, true)] (by simp [conflicting])
    have hn := hv [(1, false)] (by simp [conflicting])
    simp at hp hn
    simp [hp] at hn
  · rw [← he, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, _⟩
    have h := decodeCNF_encodeCNF φ
    rw [hφ] at h
    change none = some φ at h
    cases h
