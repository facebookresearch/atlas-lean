/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonomialPrimeRows
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # Interior Fibonomial coefficients in prime-divisible rows -/

open MetaMathlibExt

-- The interior of row five is 5,15,15,5 (the boundary coefficients are both 1).
example : fibonacciFactorial 5 / (fibonacciFactorial 1 * fibonacciFactorial 4) = 5 ∧
    fibonacciFactorial 5 / (fibonacciFactorial 2 * fibonacciFactorial 3) = 15 ∧
    fibonacciFactorial 5 / (fibonacciFactorial 0 * fibonacciFactorial 5) = 1 := by
  decide +kernel

-- Infinitude gives a genuinely new row beyond any bound, also for the exceptional prime 2.
example (B : ℕ) : ∃ n > B, ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
    fibonacciFactorial n / (fibonacciFactorial k * fibonacciFactorial (n-k)) = (2 : ℚ) * z := by
  obtain ⟨n, hn, hgt⟩ := (infinite_setOf_prime_dvd_fibonomial Nat.prime_two).exists_gt B
  exact ⟨n, hgt, hn⟩
