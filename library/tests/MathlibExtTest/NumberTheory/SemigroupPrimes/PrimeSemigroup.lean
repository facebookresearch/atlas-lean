/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.PrimeSemigroup

/-! # The ordinary two-generator case of the prime asymptotics -/

open MetaMathlibExt

private noncomputable def representedPrimes (c d : ℕ) :=
  (Finset.range (c * d - c - d + 1)).filter fun n =>
    n.Prime ∧ 0 < {p : ℕ × ℕ | c * p.1 + d * p.2 = n}.ncard

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |((representedPrimes c d).card : ℝ) - Nat.primeCounting (c * d - c - d) / 2| <
        ε * ((Nat.primeCounting (c * d - c - d) : ℝ) / 2) := by
  simpa only [representedPrimes, Nat.zero_add, Nat.one_mul, Nat.cast_zero, mul_zero, zero_add]
    using card_primes_ellNumericalSemigroup_asymptotic 0 ε hε

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |(∑ n ∈ representedPrimes c d, Real.log n) - (c : ℝ) * d / 2| <
        ε * ((c : ℝ) * d / 2) := by
  simpa only [representedPrimes, Nat.zero_add, Nat.one_mul]
    using log_sum_primes_ellNumericalSemigroup_asymptotic 0 ε hε
