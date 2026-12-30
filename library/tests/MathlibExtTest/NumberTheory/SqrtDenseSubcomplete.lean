/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtDenseSubcomplete

open MathlibExt.NumberTheory.SqrtDenseSubcompleteErdosProblem344Wanted
open Filter Finset

-- The empty subset contributes zero, even for the empty set.
example : 0 ∈ subsetSums ∅ := ⟨∅, by simp, by simp⟩

-- A single positive value cannot be used twice, even if zero is available.
example : 4 ∉ subsetSums {0, 2} := by
  rintro ⟨s, hs, he⟩
  have hsub : s ⊆ ({0, 2} : Finset ℕ) := by
    intro x hx
    simpa using hs hx
  have h := sum_le_sum_of_subset (f := fun i => i) hsub
  simp at h
  omega

-- The constant is uniform in the set, and every term uses a finite subset of that set.
example : ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℕ,
    (∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ (A ∩ Set.Icc 1 n).ncard) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, ∃ t : Finset ℕ, (t : Set ℕ) ⊆ A ∧ a + i * d = ∑ x ∈ t, x :=
  sqrtDenseSubcomplete_holds

#print axioms sqrtDenseSubcomplete_holds
