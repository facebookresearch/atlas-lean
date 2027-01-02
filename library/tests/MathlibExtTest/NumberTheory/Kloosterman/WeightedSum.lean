/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.WeightedSum

open MetaMathlibExt Complex Finset

example :
    ‖∑ a ∈ Icc 1 1 with Nat.Coprime a 1,
        (a : ℂ) * exp (2 * Real.pi * I * (1 * 0 * ((a : ZMod 1)⁻¹).val : ℕ) / 1)‖ ≤
      2 * (1 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.divisors 1).card * Real.sqrt 1 *
        Real.log (Real.exp 1 * 1) := by
  simpa only [Nat.cast_one, Nat.gcd_one_left] using
    weighted_kloosterman_sum_bound (n := 1) (k := 1) (m := 0) le_rfl le_rfl (by decide)

example :
    ‖∑ a ∈ Icc 1 12 with Nat.Coprime a 12,
        (a : ℂ) * exp (2 * Real.pi * I * (6 * 5 * ((a : ZMod 12)⁻¹).val : ℕ) / 12)‖ ≤
      2 * (12 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.divisors 12).card * Real.sqrt 6 *
        Real.log (Real.exp 1 * 12) := by
  simpa only [Nat.cast_ofNat, show Nat.gcd 12 6 = 6 by decide] using
    weighted_kloosterman_sum_bound (n := 12) (k := 6) (m := 5) (by decide) (by decide)
      (by decide)
