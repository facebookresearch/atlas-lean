/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.MahlerPowers

open PadicInt
-- At p=2 the base -1 is allowed even though it is not 1 modulo 4. Test a negative exponent.
example : mahlerSeries (p := 2) (fun k ↦ ((-1 : ℤ_[2]) - 1) ^ k) (-1 : ℤ_[2]) = -1 := by
  have ha : ‖(-1 : ℤ_[2]) - 1‖ < 1 := by
    rw [show (-1 : ℤ_[2]) - 1 = -2 by ring, norm_neg]
    exact Padic.norm_p_lt_one
  obtain ⟨-, hn, hmul, -⟩ := mahler_interpolates_powers (-1 : ℤ_[2]) ha
  have h₀ := hn 0
  have h₁ := hn 1
  simp only [Nat.cast_zero, pow_zero] at h₀
  simp only [Nat.cast_one, pow_one] at h₁
  have h := hmul (-1) 1
  rw [neg_add_cancel, h₀, h₁, mul_neg_one] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm
