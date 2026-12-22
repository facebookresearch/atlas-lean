/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the odd harmonic central binomial sum

Specializations at `m = 1`, `m = 2`, and `m = 3` check the odd harmonic normalization
and the nonzero finite corrections.

## References

* Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
  INTEGERS 26 (2026), Article A81, Corollary 9, second identity.
-/

namespace MathlibExtTest.NumberTheory
namespace HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum

open MetaMathlibExt Real

example : HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) / 4 ^ n / (n + 1 / 2 : ℝ)) π := by
  have hs := multichoose_beta_hasSum (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, realBeta,
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq,
    Real.Gamma_one, div_one, ← pow_two, Real.sq_sqrt Real.pi_pos.le] at hs
  simpa only [multichoose_half] using hs
-- Both the basic beta value and the first partial derivative are visible to clients.
example : realBeta 1 1 = 1 := by
  rw [realBeta, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

example : HasDerivAt (fun t : ℝ => (realBeta t 1 : ℂ)) (-1) 1 := by
  have h := hasDerivAt_realBeta_ofReal 1 1 one_pos one_pos
  have hh : ∀ n : ℕ, (1 : ℂ) ≠ -n := by
    intro n hn
    have hr := congrArg Complex.re hn
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa [realBeta, Real.Gamma_add_one one_ne_zero, Complex.digamma_apply_add_one _ hh] using h

private lemma odd_two : oddMultipleHarmonic 1 2 = 8 / 3 := by
  rw [oddMultipleHarmonic, Finset.powersetCard_one, Finset.sum_map,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]
  norm_num

private lemma odd_three : oddMultipleHarmonic 1 3 = 46 / 15 := by
  rw [oddMultipleHarmonic, Finset.powersetCard_one, Finset.sum_map,
    show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
  norm_num

example :
    ∑' n : ℕ, ((2 * n).choose n : ℝ) * (oddMultipleHarmonic 1 n - 2) /
      (4 ^ n * (n + 1) * ((n : ℝ) + 1 / 2) ^ 2) =
      2 * π * ((2 - 2 * Real.log 2) ^ 2 - π ^ 2 / 6) := by
  have h := centralBinom_oddHarmonic_sub_div_choose_half_sq_tsum 1 (by decide)
  norm_num [oddMultipleHarmonic_one_one,
    show Finset.Icc (1 : ℕ) 1 = {1} by decide] at h
  convert h using 1
  ring

example :
    ∑' n : ℕ, ((2 * n).choose n : ℝ) * (oddMultipleHarmonic 1 n - 8 / 3) /
      (4 ^ n * ((n + 2).choose 2 : ℝ) * ((n : ℝ) + 1 / 2) ^ 2) =
      (8 * π / 3) * ((8 / 3 - 2 * Real.log 2) ^ 2 - π ^ 2 / 6) - 32 / 3 := by
  have h := centralBinom_oddHarmonic_sub_div_choose_half_sq_tsum 2 (by decide)
  norm_num [oddMultipleHarmonic_one_one, odd_two, show Nat.choose 4 2 = 6 by decide,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide] at h
  convert h using 1
  ring

example :
    ∑' n : ℕ, ((2 * n).choose n : ℝ) * (oddMultipleHarmonic 1 n - 46 / 15) /
      (4 ^ n * ((n + 3).choose 3 : ℝ) * ((n : ℝ) + 1 / 2) ^ 2) =
      (16 * π / 5) * ((46 / 15 - 2 * Real.log 2) ^ 2 - π ^ 2 / 6) - 1088 / 45 := by
  have h := centralBinom_oddHarmonic_sub_div_choose_half_sq_tsum 3 (by decide)
  norm_num [oddMultipleHarmonic_one_one, odd_two, odd_three, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 6 3 = 20 by decide, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide] at h
  convert h using 1
  ring

end HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
end MathlibExtTest.NumberTheory
