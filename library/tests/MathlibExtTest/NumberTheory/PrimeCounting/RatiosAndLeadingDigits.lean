/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.RatiosAndLeadingDigits

-- The digit string need not itself represent a prime; internal zero digits are allowed.
example : ∃ k p : ℕ, p.Prime ∧ 10 ^ k * 100 ≤ p ∧ p < 10 ^ k * 101 :=
  Nat.exists_prime_with_leading_digits (A := 100) (by decide)

-- In particular 1, not just the ratios with distinct primes, is in the positive closure.
example : (1 : ℝ) ∈ closure {r : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = (p : ℝ) / q} :=
  Nat.Ioi_subset_closure_prime_ratios (by exact zero_lt_one)
