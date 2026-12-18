/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EqualDifferencesSqrtDenseErdosProblem331Wanted

namespace MathlibExt.NumberTheory.EqualDifferencesSqrtDenseErdosProblem331Wanted

/-- The statement is proved and available under its name. -/
example : ¬ infinitelyManyEqualDifferences := infinitelyManyEqualDifferences_refuted

/-- `spreadBits` moves binary digits to the even places: `101₂ ↦ 10001₂`. -/
example : spreadBits 5 = 17 := by
  have h1 : spreadBits 1 = 1 := by rw [spreadBits_eq]; simp [spreadBits_zero]
  have h2 : spreadBits 2 = 4 := by rw [spreadBits_eq]; simp [h1]
  rw [spreadBits_eq]; simp [h2]

/-- `10001₂ = 17` is in the first set, and `10 = 2 * 5 = 1010₂` in the second. -/
example : 17 ∈ evenPlaceNumbers ∧ 10 ∈ oddPlaceNumbers := by
  have h1 : spreadBits 1 = 1 := by rw [spreadBits_eq]; simp [spreadBits_zero]
  have h2 : spreadBits 2 = 4 := by rw [spreadBits_eq]; simp [h1]
  have h3 : spreadBits 3 = 5 := by rw [spreadBits_eq]; simp [h1]
  have h5 : spreadBits 5 = 17 := by rw [spreadBits_eq]; simp [h2]
  exact ⟨⟨5, h5⟩, ⟨3, by simp [h3]⟩⟩

/-- Unique representation as a sum of an element of each set. -/
example {s₁ t₁ s₂ t₂ : ℕ}
    (h : spreadBits s₁ + 2 * spreadBits t₁ = spreadBits s₂ + 2 * spreadBits t₂) :
    s₁ = s₂ ∧ t₁ = t₂ :=
  spreadBits_add_two_mul_inj _ _ _ _ _ rfl h

/-- Both sets are dense enough for the hypotheses of the problem. -/
example : HasSqrtGrowth evenPlaceNumbers ∧ HasSqrtGrowth oddPlaceNumbers :=
  ⟨hasSqrtGrowth_evenPlaceNumbers, hasSqrtGrowth_oddPlaceNumbers⟩

/-- There is no solution of `a₁ - a₂ = b₁ - b₂ ≠ 0` with `a_i` in the first and `b_i` in the
second set. -/
example : equalDifferenceSolutions evenPlaceNumbers oddPlaceNumbers = ∅ :=
  equalDifferenceSolutions_even_odd

end MathlibExt.NumberTheory.EqualDifferencesSqrtDenseErdosProblem331Wanted
