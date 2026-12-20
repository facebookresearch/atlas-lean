/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RogersDilogLucasUVSeries

/-! # The first odd step of the Lucas dilogarithm series for Fibonacci parameters -/

open MetaMathlibExt Real

namespace MathlibExtTest.RogersDilogLucasUVSeries

-- At k = 1 the odd powers of the second parameter cancel the initial minus sign
-- in the Fibonacci sum, while the companion sum starts with the third Lucas number.
example :
    let L : ℝ → ℝ := fun x => (∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) + log x * log (1 - x) / 2
    ∑' n : ℕ, L (1 / (5 * (Nat.fib (2 * (n + 1)) : ℝ) ^ 2)) +
      ∑' n : ℕ, L (1 / (lucasNumber (2 * n + 3) : ℝ) ^ 2) =
      L (1 / ((1 + √5) / 2) ^ 2) := by
  have h := rogersDilog_lucasUV_series_of_neg fibonacciLucasParams (by decide) (by decide) odd_one
  have hodd (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [(odd_two_mul_add_one n).neg_pow, one_pow]
  have heven (n : ℕ) : (-1 : ℝ) ^ (2 * (n + 1)) = 1 := by
    rw [(even_two_mul (n + 1)).neg_pow, one_pow]
  have hD : fibonacciLucasParams.p ^ 2 - 4 * fibonacciLucasParams.q = 5 := by decide
  rw [lucasV_one, hD] at h
  simpa only [lucasU_fibonacciLucasParams, lucasV_fibonacciLucasParams,
    show fibonacciLucasParams.p = 1 from rfl, show fibonacciLucasParams.q = -1 from rfl,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast, one_pow, pow_one, mul_one,
    one_mul, hodd, heven, neg_mul_neg, neg_neg] using h

end MathlibExtTest.RogersDilogLucasUVSeries
