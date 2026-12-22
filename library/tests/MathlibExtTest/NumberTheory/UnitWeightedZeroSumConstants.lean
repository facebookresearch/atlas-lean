/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitWeightedZeroSumConstants

/-!
# Tests for unit-weighted zero-sum constants

Check the two sharp thresholds for the trivial ring, a product of distinct primes, a prime
power, and a modulus with both a repeated prime and a distinct prime.
-/

open MetaMathlibExt
open scoped ArithmeticFunction.Omega

private abbrev Sharp (n d c : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0} d ∧
  IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod n, (∀ i ∈ Finset.Icc s t, IsUnit (a i)) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0} c

example : Sharp 1 1 1 := by
  simpa only [Sharp, Set.mem_ofPred_eq, ArithmeticFunction.cardFactors_one, pow_zero, Nat.zero_add]
    using unit_weighted_zero_sum_constants (n := 1) (hn := by decide)

example : Sharp 6 3 4 := by
  have h : Ω 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]
  simpa only [Sharp, Set.mem_ofPred_eq, h, Nat.reducePow, Nat.reduceAdd] using
    unit_weighted_zero_sum_constants (n := 6) (hn := by decide)

example : Sharp 8 4 8 := by
  have h : Ω 8 = 3 := ArithmeticFunction.cardFactors_apply_prime_pow (k := 3) Nat.prime_two
  simpa only [Sharp, Set.mem_ofPred_eq, h, Nat.reducePow, Nat.reduceAdd] using
    unit_weighted_zero_sum_constants (n := 8) (hn := by decide)

example : Sharp 12 4 8 := by
  have h : Ω 12 = 3 := by
    rw [show (12 : ℕ) = 3 * 2 ^ 2 by decide,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3),
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  simpa only [Sharp, Set.mem_ofPred_eq, h, Nat.reducePow, Nat.reduceAdd] using
    unit_weighted_zero_sum_constants (n := 12) (hn := by decide)
