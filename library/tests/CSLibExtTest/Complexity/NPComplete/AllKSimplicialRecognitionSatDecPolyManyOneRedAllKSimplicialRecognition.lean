/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionSatDecPolyManyOneRedAllKSimplicialRecognition

/-!
# Tests for `satDec_polyManyOneRed_allKSimplicialRecognition`

The reduction maps a satisfiable formula to a yes-instance and an unsatisfiable formula to a
no-instance for `K = 3`, and it decides exactly the SAT language for `K = 5`.
-/

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

/-- For `K = 3`, the satisfiable formula `x₇` maps to an all-3-simplicial graph and the
unsatisfiable formula `x₇ ∧ ¬x₇` maps to a graph that is not all-3-simplicial. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    allKSimplicialRecognitionDec 3 (f (encodeCNF [[(7, true)]])) = true ∧
    allKSimplicialRecognitionDec 3 (f (encodeCNF [[(7, true)], [(7, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_allKSimplicialRecognition 3 le_rfl
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    exact ⟨_, rfl, fun _ => true, by simp⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simp at hv

/-- For `K = 5`, the reduced instance is a yes-instance exactly when the input encodes a
satisfiable formula. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, allKSimplicialRecognitionDec 5 (f x) = true ↔ IsSATEncoded x := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_allKSimplicialRecognition 5 (by decide)
  refine ⟨f, hf, fun x => ?_⟩
  rw [← h, satDec]
  split_ifs with hx
  · exact ⟨fun _ => hx, fun _ => rfl⟩
  · exact iff_of_false (by simp) hx
