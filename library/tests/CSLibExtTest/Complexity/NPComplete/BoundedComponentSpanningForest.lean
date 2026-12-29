/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForest

/-!
# Tests for SAT reduction to bounded component spanning forest

One polynomial-time map separates a satisfiable pair of unit clauses from contradictory
unit clauses and rejects a missing length prefix.
-/

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    boundedComponentSpanningForestDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    boundedComponentSpanningForestDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    boundedComponentSpanningForestDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_boundedComponentSpanningForest
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h, satDec]
  · apply ite_eq_left
    exact ⟨_, rfl, fun x => decide (x = 0), by simp⟩
  · apply ite_eq_right
    rintro ⟨φ, he, hs⟩
    rw [encodeCNF_injective he] at hs
    simp [CNFSat] at hs
  · apply ite_eq_right
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
