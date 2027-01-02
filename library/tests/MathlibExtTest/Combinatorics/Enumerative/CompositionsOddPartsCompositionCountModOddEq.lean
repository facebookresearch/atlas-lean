/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq
import Mathlib.Tactic.LinearCombination

/-!
# Tests for odd-part composition formulas

Checks all four formulas with zero and nonzero residues. At size six and residue zero modulo two,
the circular correction is nonzero. Two colors for every part test the circular count as a sum of
power series coefficients.

Source: Joshua P. Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, Theorem 13.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq

open MetaMathlibExt

private theorem counts_six :
    compositionCountMod (setMultiplicity {a | Odd a}) 2 0 6 = 8 ∧
      circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 6 = 16 := by
  decide

private theorem counts_five :
    compositionCountMod (setMultiplicity {a | Odd a}) 4 3 5 = 3 ∧
      circularCompositionCountMod (setMultiplicity {a | Odd a}) 4 3 5 = 5 := by
  decide

example : (1 / 2 : ℂ) * ∑ k ∈ Finset.range 2,
    Complex.exp (2 * Real.pi * Complex.I / 2) ^ (k : ℤ) *
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / 2) ^ k)
        (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 6) = 8 := by
  simpa [counts_six.1] using
    (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 6) (by decide) (by decide)).1.1.symm

example : (∑ᶠ k ∈ compositionHalfIndexSet 2 6 0, (6 - k - 1).choose k) = 8 := by
  simpa only [counts_six.1] using
    (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 6) (by decide) (by decide)).1.2.symm

example : (1 / 2 : ℂ) * ∑ k ∈ Finset.range 2,
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / 2) ^ k)
      (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 6) = 18 := by
  have h := (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 6)
    (by decide) (by decide)).2.1
  norm_num only [counts_six.2, Nat.cast_ofNat] at h
  simp only [mul_zero, neg_zero, zpow_zero, one_mul] at h
  linear_combination -h

example : (∑ᶠ k ∈ compositionHalfIndexSet 2 6 0,
    (6 : ℚ) / (6 - k : ℕ) * ((6 - k).choose k : ℚ)) = 16 := by
  simpa only [counts_six.2, Nat.cast_ofNat] using
    (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 6) (by decide) (by decide)).2.2.symm

example : (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.exp (2 * Real.pi * Complex.I / 4) ^ ((k : ℤ) * (1 - (3 : ℤ))) *
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / 4) ^ k)
        (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 5) = 3 := by
  simpa only [counts_five.1, Nat.cast_ofNat] using
    (compositionCountMod_odd_eq (m := 4) (q := 3) (n := 5) (by decide) (by decide)).1.1.symm

example : (∑ᶠ k ∈ compositionHalfIndexSet 4 5 3, (5 - k - 1).choose k) = 3 := by
  simpa only [counts_five.1] using
    (compositionCountMod_odd_eq (m := 4) (q := 3) (n := 5) (by decide) (by decide)).1.2.symm

example : (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.exp (2 * Real.pi * Complex.I / 4) ^ (-((k : ℤ) * 3)) *
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / 4) ^ k)
        (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 5) = 5 := by
  simpa [counts_five.2] using
    (compositionCountMod_odd_eq (m := 4) (q := 3) (n := 5) (by decide) (by decide)).2.1.symm

example : (∑ᶠ k ∈ compositionHalfIndexSet 4 5 3,
    (5 : ℚ) / (5 - k : ℕ) * ((5 - k).choose k : ℚ)) = 5 := by
  simpa only [counts_five.2, Nat.cast_ofNat] using
    (compositionCountMod_odd_eq (m := 4) (q := 3) (n := 5) (by decide) (by decide)).2.2.symm

example : (∑ᶠ k ∈ compositionHalfIndexSet 5 3 4, (3 - k - 1).choose k) = 0 := by
  have hc : compositionCountMod (setMultiplicity {a | Odd a}) 5 4 3 = 0 := by decide
  simpa only [hc] using
    (compositionCountMod_odd_eq (m := 5) (q := 4) (n := 3) (by decide) (by decide)).1.2.symm

-- Two colors for every part. A single part `3` starts at any of `3` places and `1 + 1 + 1` has one
-- cut set, so the odd lengths of `3` give `3 * 2 + 2 ^ 3`. The even length of `2` gives `2 ^ 2`.
private theorem counts_two_colors :
    circularCompositionCountMod (fun _ => 2) 2 1 3 = 14 ∧
      circularCompositionCountMod (fun _ => 2) 2 0 2 = 4 := by
  decide

example : ∑ i ∈ Finset.range 4, (3 : ℚ) / (1 + 2 * i : ℕ) *
    PowerSeries.coeff 3 (partSeries (fun _ => 2) ^ (1 + 2 * i)) = 14 := by
  simpa only [counts_two_colors.1, Nat.cast_ofNat] using
    (circularCompositionCountMod_eq_sum_coeff_partSeries_pow (fun _ => 2)
      (m := 2) (q := 1) (n := 3) (by decide) (by decide)).symm

-- In residue zero the term `i = 0` has exponent zero and contributes nothing.
example : ∑ i ∈ Finset.range 3, (2 : ℚ) / (0 + 2 * i : ℕ) *
    PowerSeries.coeff 2 (partSeries (fun _ => 2) ^ (0 + 2 * i)) = 4 := by
  simpa only [counts_two_colors.2, Nat.cast_ofNat] using
    (circularCompositionCountMod_eq_sum_coeff_partSeries_pow (fun _ => 2)
      (m := 2) (q := 0) (n := 2) (by decide) (by decide)).symm

end MathlibExtTest.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq
