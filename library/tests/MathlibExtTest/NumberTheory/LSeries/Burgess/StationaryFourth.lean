/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.StationaryFourth
import Mathlib.Tactic.NormNum.Prime

open DirichletCharacter

-- A regular case at odd exponent, with discriminant prime to five.
example (χ : DirichletCharacter ℂ 125) (h : χ.IsPrimitive) :
    ‖χ.fourShiftSum 0 1 2 3‖ ≤ 6 * Real.sqrt 125 := by
  have h₁ := h.norm_fourShiftSum_prime_pow_le (p := 5) (k := 3) (by norm_num)
    (by decide) rfl 0 1 2 3
  norm_num at h₁
  exact h₁

-- At two, even with both pairs repeated, the discriminant only costs a factor of two.
example (χ : DirichletCharacter ℂ 2048) (h : χ.IsPrimitive) :
    ‖χ.fourShiftSum 0 0 1 1‖ ≤ 12 * Real.sqrt 2048 := by
  have h₁ := h.norm_fourShiftSum_prime_pow_le (k := 11) Nat.prime_two (by decide) rfl 0 0 1 1
  norm_num at h₁
  rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h₁
  linarith

-- Two coprime factors and a repeated conjugated shift, with all five
-- differences prime to the modulus.
example (χ : DirichletCharacter ℂ 35) (h : χ.IsPrimitive) :
    ‖χ.fourShiftSum 0 1 2 2‖ ≤ 36 * Real.sqrt 35 := by
  have h₁ := h.norm_fourShiftSum_gcd_le 0 1 2 2
  rw [show (35 : ℕ).primeFactors.card = 2 by
    rw [show 35 = 5 * 7 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 5 by norm_num).primeFactors, (show Nat.Prime 7 by norm_num).primeFactors]
    decide] at h₁
  norm_num at h₁
  exact h₁
