/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealQuadraticPrimeNorms

-- The two signs are interchangeable for the first form, but not for the second.
example : ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = 7 :=
  (Nat.prime_eq_sq_sub_two_sq_iff (p := 7) (by decide)).mpr (by decide)

example : (∃ x y : ℤ, 3 * y ^ 2 - x ^ 2 = 11) ∧ ¬∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = 11 := by
  obtain ⟨pos, neg⟩ := Nat.prime_eq_signed_sq_sub_three_sq_iff (p := 11) (by decide)
  exact ⟨neg.mpr (by decide), fun h ↦ (by decide : 11 % 12 ≠ 1) (pos.mp h)⟩
