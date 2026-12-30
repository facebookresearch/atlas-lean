/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.LocalTwists

open DirichletCharacter

-- At level 27, a shift by a multiple of three leaves a nonconstant linear phase.
example (χ : DirichletCharacter ℂ 27) (h : χ.IsPrimitive) :
    ∑ t : ZMod 27, χ (1 + 3 * t + 9 * t ^ 2) = 0 :=
  h.sum_quadratic_eq_zero (s := 3) (by decide) (by decide) (by decide)

-- At level nine, both coefficients lie on the last layer.
example (χ : DirichletCharacter ℂ 9) (h : χ.IsPrimitive) :
    ‖∑ t : ZMod 9, χ (1 + 3 * t + 3 * t ^ 2)‖ * Real.sqrt 3 ≤ 9 := by
  simpa using h.norm_sum_quadratic_mul_sqrt_le (a := 3) (b := 3) Nat.prime_three
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- The same factors work for repeated and distinct shifts.
example (χ : DirichletCharacter ℂ 35) (h : χ.IsPrimitive) :
    ∃ ψ : DirichletCharacter ℂ 5, ∃ ξ : DirichletCharacter ℂ 7,
      ∀ a b c d, χ.fourShiftSum a b c d = ψ.fourShiftSum a b c d * ξ.fourShiftSum a b c d := by
  obtain ⟨ψ, ξ, _, _, he⟩ := IsPrimitive.fourShiftSum_mul (m := 5) (n := 7) h (by decide)
  exact ⟨ψ, ξ, he⟩
