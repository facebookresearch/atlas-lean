/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HarmoniousColoring

/-!
# Tests for the reduction to harmonious coloring

One polynomial-time map separates compatible unit clauses from contradictory ones and
rejects every malformed input.
-/

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    harmoniousColoringDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    harmoniousColoringDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → harmoniousColoringDec (f x) = false := by
  classical
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_harmoniousColoring
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    refine ⟨_, rfl, fun i => decide (i = 0), ?_⟩
    intro c hc
    simp at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp at ht hf
    simp_all
  · intro x hx
    rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, rfl, _⟩
    simp at hx
