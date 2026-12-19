/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIIIsEquivalent
import Mathlib.Tactic.NormNum

/-!
# Tests for prime-weighted type III alternating hyperharmonic power sums

These tests specialize all eight asymptotics at `α = m = y = 2` and `p = q = 3`,
and check the even-order prime-cutoff sum at `y = 1`, where the logarithm exponent is negative.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 17 (`jis-2024-24.4.1-thm-17`).
-/

namespace MathlibExtTest.NumberTheory

namespace HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIIIsEquivalent

open MetaMathlibExt Asymptotics Filter Finset

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 5 l) ^ 2) ~[atTop]
    fun x : ℕ => alternatingZeta 3 ^ 2 * (x : ℝ) ^ 7 * Real.log x ^ 2 / 448 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 5 l) ^ 2) ~[atTop]
    fun x : ℕ => alternatingZeta 3 ^ 2 * (x : ℝ) ^ 7 / (448 * Real.log x ^ 5) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 4 l) ^ 2) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 5 * Real.log x ^ 4 / 80 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 4 l) ^ 2) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 5 / (80 * Real.log x) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 4
          (2 * l - 1)) ^ 2) ~[atTop]
    fun x : ℕ => ((∑' i : ℕ, 1 / (i : ℝ) ^ 3) + alternatingZeta 3) ^ 2 *
      (x : ℝ) ^ 5 * Real.log x ^ 2 / 20 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 4
          (2 * l - 1)) ^ 2) ~[atTop]
    fun x : ℕ => ((∑' i : ℕ, 1 / (i : ℝ) ^ 3) + alternatingZeta 3) ^ 2 *
      (x : ℝ) ^ 5 / (20 * Real.log x ^ 3) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 4 (2 * l)) ^ 2) ~[atTop]
    fun x : ℕ => ((∑' i : ℕ, 1 / (i : ℝ) ^ 3) - alternatingZeta 3) ^ 2 *
      (x : ℝ) ^ 5 * Real.log x ^ 2 / 20 := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.1
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 3) 4 (2 * l)) ^ 2) ~[atTop]
    fun x : ℕ => ((∑' i : ℕ, 1 / (i : ℝ) ^ 3) - alternatingZeta 3) ^ 2 *
      (x : ℝ) ^ 5 / (20 * Real.log x ^ 3) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2
  norm_num [Nat.factorial] at h
  simpa only [one_div] using h

example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter
      (fun l => Nat.nth Nat.Prime (l - 1) ≤ x),
      (Nat.nth Nat.Prime (l - 1) : ℝ) ^ 2 *
        (signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 2 l) ^ 2) ~[atTop]
    fun x : ℕ => (x : ℝ) ^ 3 / (12 * Real.log x ^ (-1 : ℤ)) := by
  have h := (sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 2) (m := 2) (p := 3) (q := 3) (y := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  norm_num [Nat.factorial] at h
  simpa only [zpow_neg_one] using h

end HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIIIsEquivalent

end MathlibExtTest.NumberTheory
