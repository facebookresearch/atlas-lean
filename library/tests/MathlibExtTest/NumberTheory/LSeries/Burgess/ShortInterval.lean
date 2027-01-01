/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.ShortInterval

open Filter Finset DirichletCharacter

example : ∀ᶠ q : ℕ in atTop, 1 + Real.log q ≤ Real.sqrt q := by
  simp_rw [Real.sqrt_eq_rpow]
  exact Real.eventually_one_add_log_natCast_le_rpow (by norm_num)

-- At ε = 1/80 the exponent on the conductor is 1/5.
example : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ H : ℕ, (H : ℝ) ≤ (q : ℝ) ^ (5 / 8 : ℝ) →
      ‖∑ i ∈ range H, χ (1 + i)‖ ≤ 2 * (q : ℝ) ^ (1 / 5 : ℝ) * Real.sqrt H := by
  filter_upwards [eventually_burgess_short (by norm_num : (0 : ℝ) < 1 / 80)] with q h
  intro _ χ hχ H hH
  simpa only [show (3 : ℝ) / 16 + 1 / 80 = 1 / 5 by norm_num] using h χ hχ H hH 1
