/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GroupTheory.UniversalTheorySolubleGroupsKourovka1Problem30

open MathlibExt.GroupTheory.UniversalTheorySolubleGroupsKourovka1Problem30Wanted

-- The letter `(i, false)` is the inverse of the variable `xᵢ`.
example {G : Type} [Group G] (x : ℕ → G) :
    evalWord x [(0, true), (1, false), (0, true)] = x 0 * (x 1)⁻¹ * x 0 := by
  simp [evalWord, mul_assoc]

-- The sentence `∀ x₀, x₀ ≠ 1 ∨ x₀⁻¹ = 1` holds in every group.
example : solubleGroupsUniversalTheory [[(false, [(0, true)]), (true, [(0, false)])]] := by
  intro G _ _ x c hc
  obtain rfl := List.mem_singleton.1 hc
  by_cases h : x 0 = 1
  · exact ⟨(true, [(0, false)]), by simp, by simp [evalWord, h]⟩
  · exact ⟨(false, [(0, true)]), by simp, by simp [evalWord, h]⟩

-- The sentence `∀ x₀, x₀ = 1` fails in the infinite cyclic group, which is soluble.
example : ¬ solubleGroupsUniversalTheory [[(true, [(0, true)])]] := by
  intro h
  obtain ⟨l, hl, h⟩ := h (Multiplicative ℤ) inferInstance
    (fun _ ↦ Multiplicative.ofAdd 1) _ (List.mem_singleton.2 rfl)
  obtain rfl := List.mem_singleton.1 hl
  simp [evalWord] at h

-- A sentence with an empty clause holds in no group, and one with no clause in every group.
example : ¬ solubleGroupsUniversalTheory [[]] := fun h ↦ by
  simpa using h (Multiplicative ℤ) inferInstance 1 [] (List.mem_singleton.2 rfl)

example : solubleGroupsUniversalTheory [] := fun _ _ _ _ _ hc ↦ absurd hc (by simp)

example : ¬ ComputablePred solubleGroupsUniversalTheory :=
  solubleGroupsUniversalTheoryDecidable_refuted
