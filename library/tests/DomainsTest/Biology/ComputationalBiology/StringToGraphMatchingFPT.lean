/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingFPT

/-!
# Tests for fixed-parameter tractability of compatibility with labels of length one
-/

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

-- A loop lets the only vertex read a query of two equal symbols, so the padded procedure accepts.
open Classical in
example : ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
    A (bitEncode ((1, [(0, 0)], [[0]], [7, 7]) : CompatibilityInstance ℕ),
      List.replicate (f 2) true) = true := by
  obtain ⟨f, hf, A, hA, h⟩ := unitCompatibility_fpt
  refine ⟨f, hf, A, hA, ?_⟩
  refine (h ((1, [(0, 0)], [[0]], [7, 7]) : CompatibilityInstance ℕ)
    (by simp [HasUnitLabels])).trans (decide_eq_true ?_)
  refine ⟨⟨rfl, by simp⟩, [0, 0], by simp [IsPath, instanceGraph], fun _ => [7], fun v => ?_, rfl⟩
  rw [Subsingleton.elim v 0]
  rfl

-- The same vertex cannot read two different symbols, so the padded procedure rejects.
open Classical in
example : ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → Bool, IsPolyTime A ∧
    A (bitEncode ((1, [(0, 0)], [[0]], [7, 8]) : CompatibilityInstance ℕ),
      List.replicate (f 2) true) = false := by
  obtain ⟨f, hf, A, hA, h⟩ := unitCompatibility_fpt
  refine ⟨f, hf, A, hA, ?_⟩
  refine (h ((1, [(0, 0)], [[0]], [7, 8]) : CompatibilityInstance ℕ)
    (by simp [HasUnitLabels])).trans (decide_eq_false ?_)
  rintro ⟨-, hc⟩
  have hσ : ∀ v, (instanceLabel ((1, [(0, 0)], [[0]], [7, 8]) : CompatibilityInstance ℕ) v).length
      = 1 := fun v => by rw [Subsingleton.elim v 0]; rfl
  obtain ⟨p, -, hl, hp⟩ := (hasCompatiblePath_iff_of_length_one hσ).1 hc
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have := hp 0 1 (by simp [Subsingleton.elim a b])
  simp at this
