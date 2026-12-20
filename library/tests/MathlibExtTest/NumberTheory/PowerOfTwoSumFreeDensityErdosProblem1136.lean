/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136

/-!
# Tests for dense sets with no sum a power of two

The existence theorem gives a dense set excluding powers of two and, for every member,
its nonnegative complements to powers of two. These test equal and arbitrary summands.

Source: T. F. Bloom, Erdős Problems, Problem #1136, https://www.erdosproblems.com/1136.
-/

namespace MathlibExtTest.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136

open MathlibExt.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136Wanted

example : ∃ A : Set ℕ, 1 / 3 < A.lowerDensity ∧ ∀ k : ℕ, 2 ^ k ∉ A := by
  obtain ⟨A, hd, hA⟩ := powerOfTwoSumFreeLowerDensityAboveThird_holds
  refine ⟨A, hd, ?_⟩
  intro k hk
  exact hA _ hk _ hk (k + 1) (by simp [pow_succ, Nat.mul_two])

example : ∃ A : Set ℕ, 1 / 3 < A.lowerDensity ∧
    ∀ a ∈ A, ∀ k : ℕ, a ≤ 2 ^ k → 2 ^ k - a ∉ A := by
  obtain ⟨A, hd, hA⟩ := powerOfTwoSumFreeLowerDensityAboveThird_holds
  refine ⟨A, hd, ?_⟩
  intro a ha k hak hb
  exact hA a ha _ hb k (Nat.add_sub_of_le hak)

end MathlibExtTest.NumberTheory.PowerOfTwoSumFreeDensityErdosProblem1136
