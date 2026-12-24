/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherThetaDivisorRecursions

/-!
# Square and triangular shifts and divisor convolutions at small indices
-/

open MetaMathlibExt Finset
open scoped ArithmeticFunction.sigma

private def D (n : ℕ) := ∑ d ∈ n.divisors with Odd (n / d), (d : ℤ)
private def F (n : ℕ) := ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ)
private def S (n : ℕ) := (σ 1 n : ℤ) - 4 * (if 4 ∣ n then (σ 1 (n / 4) : ℤ) else 0)
private def bar (n : ℕ) := ∑ d ∈ n.divisors with Odd (n / d), (d : ℤ) ^ 3
private def tilde (n : ℕ) := ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ 3

-- Four is a square with a negative correction, but is not triangular.
example : D 4 + 2 * ∑ j ∈ Icc 1 4, (-1) ^ j * D (4 - j ^ 2) = -4 := by
  have h := (glaisher_theta_divisor_recursions 4 (by decide)).1
  rwa [ite_eq_left (show IsSquare (4 : ℕ) from ⟨2, rfl⟩)] at h

example : ∑ j ∈ range 5, F (4 - j * (j + 1) / 2) = 0 := by
  have h := (glaisher_theta_divisor_recursions 4 (by decide)).2.1
  apply h.trans (ite_eq_right ?_)
  rintro ⟨j, hj⟩
  by_cases hle : j ≤ 2
  · have := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1); omega
  · have hge : 3 ≤ j := by omega
    have := Nat.mul_le_mul hge (Nat.add_le_add_right hge 1); omega

example : ∑ j ∈ range 4, F (3 - j * (j + 1) / 2) = 3 :=
  (glaisher_theta_divisor_recursions 3 (by decide)).2.1.trans (ite_eq_left ⟨2, rfl⟩)

-- At a multiple of four the correction σ(n/4) contributes on the right.
example : 8 * ∑ j ∈ Ioo 0 4, (-1) ^ (j + 1) * D j * S (4 - j) = 16 :=
  (glaisher_theta_divisor_recursions 4 (by decide)).2.2.1.trans (by decide)

example : 4 * ∑ j ∈ Icc 1 2, F j * (σ 1 (5 - 2 * j) : ℤ) = 12 :=
  (glaisher_theta_divisor_recursions 2 (by decide)).2.2.2.1.trans (by decide)

-- The strict interval has one term; the closed interval also includes the endpoint j = 2.
example : 16 * ∑ j ∈ Ioo 0 2, D j * tilde (2 - j) = 16 :=
  (glaisher_theta_divisor_recursions 2 (by decide)).2.2.2.2.1.trans (by decide)

example : 8 * ∑ j ∈ Icc 1 2, F j * bar (3 - j) = 56 :=
  (glaisher_theta_divisor_recursions 2 (by decide)).2.2.2.2.2.trans (by decide)
