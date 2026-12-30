/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.DyadicUpper

/-!
# The estimate applies to the empty set
-/

open MathlibExt.NumberTheory.SquarefullSums

open Filter Finset Real

example : ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ s : Finset ℕ,
    (∀ n ∈ s, n ≤ 2 ^ j ∧ n ∈ (∅ : Set ℕ)) → ∑ n ∈ s, (n : ℝ)⁻¹ ≤ C * √j := by
  apply dyadic_upper ∅ (show (0 : ℝ) < 1 from zero_lt_one)
  filter_upwards with x
  simp only [Set.notMem_empty, and_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_zero]
  exact div_nonneg (mul_nonneg zero_le_one (Nat.cast_nonneg _)) (sqrt_nonneg _)
