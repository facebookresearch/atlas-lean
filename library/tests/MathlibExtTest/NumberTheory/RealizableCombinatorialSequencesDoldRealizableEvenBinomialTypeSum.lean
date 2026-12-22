/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealizableCombinatorialSequencesDoldRealizableEvenBinomialTypeSum

/-!
# Tests for even-binomial-type realizability

The examples use both boundary choices for the positive central-binomial exponent.
-/

open MetaMathlibExt

example : doldRealizable fun n => ((∑ k ∈ Finset.range (n + 1),
    n.choose (2 * k) * (2 * k).choose k : ℕ) : ℤ) := by
  simpa using doldRealizable_evenBinomialTypeSum 1 0 1 0 (by decide) (by decide)

example : doldRealizable fun n => ((∑ k ∈ Finset.range (n + 1),
    n.choose (2 * k) * (2 * (n - k)).choose (n - k) : ℕ) : ℤ) := by
  simpa using doldRealizable_evenBinomialTypeSum 1 0 0 1 (by decide) (by decide)

example (n : ℕ) (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      ((∑ k ∈ Finset.range (n / d + 1),
        (n / d).choose (2 * k) ^ 2 * (n / d + k).choose k ^ 3 *
          (2 * k).choose k * (2 * (n / d - k)).choose (n / d - k) ^ 2 : ℕ) : ℤ) := by
  simpa using (doldRealizable_evenBinomialTypeSum 2 3 1 2 (by decide) (by decide) n hn).1

example (n : ℕ) (hn : 0 < n) :
    0 ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      ((∑ k ∈ Finset.range (n / d + 1),
        (n / d).choose (2 * k) ^ 2 * (n / d + k).choose k ^ 3 *
          (2 * k).choose k * (2 * (n / d - k)).choose (n / d - k) ^ 2 : ℕ) : ℤ) := by
  simpa using (doldRealizable_evenBinomialTypeSum 2 3 1 2 (by decide) (by decide) n hn).2
