/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorSumCongruences

/-! # Tests for Glaisher's divisor sum congruences -/

open scoped ArithmeticFunction.sigma

local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
local notation "σbar₃" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ) ^ 3

open MetaMathlibExt

example : (∑ j ∈ Finset.range 3, σ₁ (5 - j * (j + 1))) ≡ 0 [ZMOD 5] :=
  (glaisher_divisor_sum_congruences 2 (by decide)).1 (by decide)

open Classical in
example : (∑ j ∈ Finset.range 4, σ₁ (3 - j * (j + 1) / 2)) ≡ 3 [ZMOD 4] := by
  have h : ∃ k : ℕ, k * (k + 1) / 2 = 3 := ⟨2, by decide⟩
  simpa only [ite_eq_left h, Nat.cast_ofNat]
    using (glaisher_divisor_sum_congruences 3 (by decide)).2.1

open Classical in
example : (∑ j ∈ Finset.range 3, σ₁ (2 - j * (j + 1) / 2)) ≡ 0 [ZMOD 4] := by
  have h : ¬ ∃ k : ℕ, k * (k + 1) / 2 = 2 := by
    rintro ⟨k, hk⟩
    have hb : k < 3 := by
      by_contra! h
      have h₁ := Nat.mul_le_mul h (show 4 ≤ k + 1 by omega)
      omega
    interval_cases k <;> simp at hk
  simpa only [ite_eq_right h] using (glaisher_divisor_sum_congruences 2 (by decide)).2.1

example : σ₁ 2 + 2 * ∑ j ∈ Finset.Icc 1 2, σ₁ (2 - j ^ 2) ≡ 0 [ZMOD 5] :=
  (glaisher_divisor_sum_congruences 2 (by decide)).2.2.1 (by decide) (by decide)

example : σ₁ 3 + 2 * ∑ j ∈ Finset.Icc 1 3, σ₁ (3 - j ^ 2) ≡ 0 [ZMOD 5] :=
  (glaisher_divisor_sum_congruences 3 (by decide)).2.2.1 (by decide) (by decide)

example : (∑ j ∈ Finset.range 4, σbar₃ (3 - j * (j + 1) / 2)) ≡ 0 [ZMOD 9] :=
  (glaisher_divisor_sum_congruences 2 (by decide)).2.2.2 (by decide)
