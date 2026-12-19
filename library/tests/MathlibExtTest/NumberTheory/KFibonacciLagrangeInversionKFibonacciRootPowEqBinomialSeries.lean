/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for powers of the dominant k-Fibonacci root

Specialize the binomial series to the golden ratio at powers one and six, and to a
positive root of the cubic characteristic equation at power one.
The golden-ratio cases cover negative and positive correction exponents and signed
binomial coefficients.

## References

* Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
  k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
  (arXiv `2307.14763`), Theorem 3.
-/

namespace MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries

private lemma goldenRatio_root : Real.goldenRatio ^ 2 =
    ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
  simp [Finset.sum_range_succ, add_comm]

example : HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
    ((Ring.choose ((3 * ℓ + 1 : ℕ) : ℤ) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ))
    (4 * (2 - Real.goldenRatio)) := by
  obtain ⟨S, hs, he⟩ := MetaMathlibExt.kFibonacci_root_pow_eq_binomial_series
    2 1 (by omega) (by omega) Real.goldenRatio Real.goldenRatio_pos goldenRatio_root
  have hS : S = 4 * (2 - Real.goldenRatio) := by norm_num at he; linarith
  rw [hS] at hs
  convert hs using 1
  funext ℓ
  congr 4
  omega

example : HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
    ((Ring.choose ((3 * ℓ + 2 : ℕ) - (6 : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ))
    ((59 - 8 * Real.goldenRatio) / 48) := by
  obtain ⟨S, hs, he⟩ := MetaMathlibExt.kFibonacci_root_pow_eq_binomial_series
    2 6 (by omega) (by omega) Real.goldenRatio Real.goldenRatio_pos goldenRatio_root
  have hpow : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
    have hsq := Real.goldenRatio_sq
    have hcube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      calc
        _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [pow_succ, hsq]
        _ = _ := by nlinarith [hsq]
    calc
      _ = (Real.goldenRatio ^ 3) ^ 2 := pow_mul _ _ _
      _ = (2 * Real.goldenRatio + 1) ^ 2 := by rw [hcube]
      _ = _ := by nlinarith [hsq]
  have hS : S = (59 - 8 * Real.goldenRatio) / 48 := by
    norm_num at he
    rw [hpow] at he
    linarith
  rw [hS] at hs
  convert hs using 1
  funext ℓ
  congr 4
  omega

example (α : ℝ) (hα : 0 < α) (hroot : α ^ 3 = 1 + α + α ^ 2) :
    HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
      ((Ring.choose ((4 * ℓ + 2 : ℕ) : ℤ) ℓ : ℤ) : ℝ) / 2 ^ (4 * ℓ))
      (8 * (2 - α)) := by
  have hroot' : α ^ 3 = ∑ i ∈ Finset.range 3, α ^ i := by
    simpa [Finset.sum_range_succ, add_assoc] using hroot
  obtain ⟨S, hs, he⟩ := MetaMathlibExt.kFibonacci_root_pow_eq_binomial_series
    3 1 (by omega) (by omega) α hα hroot'
  have hS : S = 8 * (2 - α) := by norm_num at he; linarith
  rw [hS] at hs
  convert hs using 1
  funext ℓ
  congr 4
  omega

end MathlibExtTest.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries
