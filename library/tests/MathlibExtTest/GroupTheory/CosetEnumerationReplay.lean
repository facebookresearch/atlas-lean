/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CosetEnumerationReplay
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.IntervalCases

/-! # Tests for the replay of coset enumerations -/

open MathlibExt.GroupTheory.CosetReplay

-- The relations `a * b * a⁻¹ = b ^ 2` and `b * a * b⁻¹ = a ^ 2` force `a = 1`. The letters
-- `0, 1, 2, 3` stand for `a, a⁻¹, b, b⁻¹`.
example {G : Type*} [Group G] {a b : G} (h₁ : a * b * a⁻¹ = b ^ 2) (h₂ : b * a * b⁻¹ = a ^ 2) :
    a = 1 := by
  have h : a ∈ (⊥ : Subgroup G) := by
    refine mem_of_check ⊥ (fun l => [a, a⁻¹, b, b⁻¹].getD l 1) (fun l => [1, 0, 3, 2].getD l l)
      ?_ [([0, 2, 1, 3, 3], 1), ([2, 0, 3, 1, 1], 1)] ?_ [] (by simp)
      [(0, 1), (0, 3), (1, 1), (2, 1), (0, 0)] [(4, 1, 2), (0, 0, 4), (5, 0, 3), (1, 1, 3)] 0
      (by decide +kernel)
    · intro l hl
      interval_cases l <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_⟩
      · simp [← mul_assoc, h₁, sq]
      · simp [← mul_assoc, h₂, sq]
  simpa using h

-- A replay that stops too early proves nothing.
example : check (fun l => [1, 0, 3, 2].getD l l) [([0, 2, 1, 3, 3], 1), ([2, 0, 3, 1, 1], 1)] []
    [(0, 1), (0, 3), (1, 1), (2, 1), (0, 0)] [(4, 1, 2), (0, 0, 4), (5, 0, 3)] 0 = false := by
  decide +kernel

-- A letter outside the alphabet is refused.
example : check (fun l => l) [([9], 1)] [] [] [(0, 0, 0)] 9 = false := by
  decide +kernel

-- The table of left multiplication for `⟨s, t | s ^ 2, t ^ 2, (s * t) ^ 3⟩`, a group of order 6:
-- its points are `1, s, t, s * t, t * s, t * s * t`, in the order in which they are defined.
example : ((List.range 6).all fun i => (List.range 2).all fun l =>
    getField (replay (fun l => l) [([0, 1], 3)] [] [(0, 0), (0, 1), (2, 0), (1, 1), (3, 1)]
      [(5, 0, 0)]).1 (8 * i + l) != 0) = true := by
  decide +kernel
