/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AvoidedSubsetSum

/-!
# Tests for subset-sum avoidance
-/

open MathlibExt.NumberTheory.AvoidedSubsetSumErdosProblem771Wanted

example (n : ℕ) : IsSubsetSumAvoiding n 0 := by
  intro m hm
  refine ⟨∅, Finset.empty_subset _, rfl, fun T hT => ?_⟩
  rw [Finset.subset_empty.mp hT]
  simpa using Nat.ne_of_lt hm

example : ¬ IsSubsetSumAvoiding 1 1 := by
  intro h
  obtain ⟨S, hS, hcard, hT⟩ := h 1 le_rfl
  have hEq : S = Finset.Icc 1 1 := Finset.eq_of_subset_of_card_le hS (by simp [hcard])
  exact hT S (Finset.Subset.refl _) (by simp [hEq])

example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ k : ℕ, IsSubsetSumAvoiding n k → (k : ℝ) ≤ (1 / 2 + ε) * (n / Real.log n) :=
  (subsetSumAvoidingAsymptotic_holds ε hε).mono fun _ hn => hn.2
