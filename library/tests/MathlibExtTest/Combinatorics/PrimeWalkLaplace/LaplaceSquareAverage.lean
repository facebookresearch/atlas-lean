/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceSquareAverage

/-!
# Quadratic sums at small moduli
-/

open MathlibExt.Combinatorics.PrimeWalk

example : ‖∑ x : ZMod 12 with 4 ∣ x.val, ZMod.stdAddChar (1 * x ^ 2)‖ ≤
    Real.sqrt (2 * (12 : ℕ)) :=
  norm_sum_squares_multiples_le (by decide) isUnit_one

example (u : (ZMod 8)ˣ) :
    ‖(∑ v : (ZMod 8)ˣ, ZMod.stdAddChar (u.val * v.val ^ 2)) / ((8 : ℕ).totient : ℂ)‖ ≤
      256 ^ 6 * Real.sqrt 2 * ((8 : ℕ) : ℝ) ^ (-(1 / 4) : ℝ) :=
  norm_unit_square_average_le u.isUnit

example (a : ZMod 1) (ha : IsUnit a) :
    ‖∑ x : ZMod 1 with 1 ∣ x.val, ZMod.stdAddChar (a * x ^ 2)‖ ≤
      Real.sqrt (2 * (1 : ℕ)) :=
  norm_sum_squares_multiples_le (dvd_refl _) ha
