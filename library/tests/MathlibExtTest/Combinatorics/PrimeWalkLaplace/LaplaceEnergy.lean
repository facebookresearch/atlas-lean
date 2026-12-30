/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceEnergy

/-!
# The two weights at the boundary exponents
-/

open MathlibExt.Combinatorics.PrimeWalk Finset Filter Real

example (b : ℕ) (hb : b ≤ cutoff 100) :
    ∑ n ∈ range b, rho 1 n * |log n| ≤ (100 : ℝ) ^ 4 := by
  apply short_bound le_rfl le_rfl _ hb
  exact fun n => Or.inr (abs_of_nonneg (log_natCast_nonneg n)).le

example : ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
    ∑ n ∈ S, rho (1 + step X) n * (n.divisors.card : ℝ) ^ 2 ≤ X ^ 80 := by
  filter_upwards [energy_bound] with X h
  exact h le_rfl (a := fun n => n.divisors.card) fun n =>
    Or.inl (abs_of_nonneg (Nat.cast_nonneg _)).le
