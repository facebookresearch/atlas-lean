/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackSatDecPolyManyOneRedPartiallyOrderedKnapsack

/-!
# Tests for the SAT reduction to partially ordered knapsack

The reduction witness supplies polynomial-time computation and decision preservation
for satisfiable, contradictory, and malformed SAT inputs.
-/

open MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = partiallyOrderedKnapsackDec (f x)) :=
  satDec_polyManyOneRed_partiallyOrderedKnapsack

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partiallyOrderedKnapsackDec (f (encodeCNF [[(2, true)], [(3, false)]])) = true ∧
    partiallyOrderedKnapsackDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    partiallyOrderedKnapsackDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_partiallyOrderedKnapsack
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he]
    simp only [satDec, SATLang, Set.mem_ofPred_eq, IsSATEncoded]
    apply ite_eq_left
    refine ⟨_, rfl, fun n => decide (n = 2), ?_⟩
    simp
  · rw [← he]
    simp only [satDec, SATLang, Set.mem_ofPred_eq, IsSATEncoded]
    apply ite_eq_right
    rintro ⟨φ, hh, v, hv⟩
    obtain rfl := encodeCNF_injective hh
    have h₁ := hv [(2, true)] (by simp)
    have h₂ := hv [(2, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    simp_all
  · rw [← he]
    simp only [satDec, SATLang, Set.mem_ofPred_eq, IsSATEncoded]
    apply ite_eq_right
    rintro ⟨φ, hh, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [hh] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
