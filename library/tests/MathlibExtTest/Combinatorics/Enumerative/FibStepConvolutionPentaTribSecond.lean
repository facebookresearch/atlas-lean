/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionPentaTribSecond
import Mathlib.Tactic.Linarith

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- Compute from the public denominator equation, without unfolding the sequences.
private lemma denominator_coeff (m k : ℕ) :
    (fibStep m k : ℚ) - ∑ j ∈ Finset.Icc 1 m, (fibStep m (k - j) : ℚ) =
      if k = 1 then 1 else 0 := by
  have h := congrArg (coeff k (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
  have hc : coeff k (fibStepGF m) = (fibStep m k : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 k
  simpa only [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, hc,
    coeff_X_pow_mul_fibStepGF, coeff_X] using h

-- Index two is the first nonzero convolution: only the term at j = 1 contributes.
example : 2 * ∑ j ∈ Finset.range 3, fibStep 5 j * fibStep 3 (2 - j) = 2 := by
  have p₀ := denominator_coeff 5 0
  have p₁ := denominator_coeff 5 1
  have t₀ := denominator_coeff 3 0
  have t₁ := denominator_coeff 3 1
  norm_num [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide] at p₀ p₁ t₀ t₁
  have hp₀ : fibStep 5 0 = 0 := by exact_mod_cast (show (fibStep 5 0 : ℚ) = 0 by linarith)
  have hp₁ : fibStep 5 1 = 1 := by exact_mod_cast (show (fibStep 5 1 : ℚ) = 1 by linarith)
  have ht₀ : fibStep 3 0 = 0 := by exact_mod_cast (show (fibStep 3 0 : ℚ) = 0 by linarith)
  have ht₁ : fibStep 3 1 = 1 := by exact_mod_cast (show (fibStep 3 1 : ℚ) = 1 by linarith)
  norm_num [Finset.sum_range_succ, hp₀, hp₁, ht₀, ht₁]

-- The shifted expression at the same index gives -120 + 2*61 - 31 + 2*16 + 8 - 13 + 4.
example : -fibStep 5 9 + 2 * fibStep 5 8 - fibStep 5 7 + 2 * fibStep 5 6 +
    fibStep 5 5 - fibStep 3 6 + fibStep 3 4 = 2 := by
  have p₀ := denominator_coeff 5 0
  have p₁ := denominator_coeff 5 1
  have p₂ := denominator_coeff 5 2
  have p₃ := denominator_coeff 5 3
  have p₄ := denominator_coeff 5 4
  have p₅ := denominator_coeff 5 5
  have p₆ := denominator_coeff 5 6
  have p₇ := denominator_coeff 5 7
  have p₈ := denominator_coeff 5 8
  have p₉ := denominator_coeff 5 9
  have t₀ := denominator_coeff 3 0
  have t₁ := denominator_coeff 3 1
  have t₂ := denominator_coeff 3 2
  have t₃ := denominator_coeff 3 3
  have t₄ := denominator_coeff 3 4
  have t₅ := denominator_coeff 3 5
  have t₆ := denominator_coeff 3 6
  norm_num [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide] at p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ t₀ t₁ t₂ t₃ t₄ t₅ t₆
  exact_mod_cast (show -(fibStep 5 9 : ℚ) + 2 * fibStep 5 8 - fibStep 5 7 + 2 * fibStep 5 6 +
    fibStep 5 5 - fibStep 3 6 + fibStep 3 4 = 2 by linarith)

-- A client can use the public theorem at the lower endpoint.
example : 2 * ∑ j ∈ Finset.range 1, fibStep 5 j * fibStep 3 (0 - j) =
    -fibStep 5 7 + 2 * fibStep 5 6 - fibStep 5 5 + 2 * fibStep 5 4 +
      fibStep 5 3 - fibStep 3 4 + fibStep 3 2 :=
  two_mul_sum_penta_mul_trib' 0

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
