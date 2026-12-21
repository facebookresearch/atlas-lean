/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.PrimitiveDiscriminantCongruence

open BinaryQuadraticForm

example : ∃ a b c x y : ℤ, discrim a b c = -12 ∧ Int.gcd x y = 1 ∧
    a * x ^ 2 + b * x * y + c * y ^ 2 = 2 :=
  (exists_primitive_representation_iff (-12) 2).mpr ⟨2, by decide⟩

example : ¬ ∃ a b c x y : ℤ, discrim a b c = -4 ∧ a * x ^ 2 + b * x * y + c * y ^ 2 = 3 := by
  intro H
  obtain ⟨t, ht⟩ := (exists_representation_prime_iff (D := -4) (p := 3) (by decide)
    (by decide) (by decide)).mp H
  have h := Int.emod_eq_zero_of_dvd ht
  rw [Int.sub_emod, pow_two, Int.mul_emod] at h
  have hb := Int.emod_nonneg t (by decide : (3 : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos t (by decide : 0 < (3 : ℤ))
  interval_cases t % 3 <;> norm_num at h
