/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.VonMangoldtSum

/-! # The ordinary two-generator case of the von Mangoldt asymptotic -/

open ArithmeticFunction MetaMathlibExt

private def represented (c d : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (c * d - c - d)).filter fun n => ∃ x ≤ d, ∃ y ≤ c, n = c * x + d * y

-- The sum runs over 3, 6, 7, 9 and 10, so it counts the prime power 9 besides the primes 3 and 7.
example : represented 3 7 = {3, 6, 7, 9, 10} := by decide

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |(∑ n ∈ represented c d, Λ n) - ((c * d - c - d : ℕ) : ℝ) / 2| <
        ε * (((c * d - c - d : ℕ) : ℝ) / 2) := by
  simpa only [represented, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    using vonMangoldt_sum_ellNumericalSemigroup_asymptotic 0 ε hε
