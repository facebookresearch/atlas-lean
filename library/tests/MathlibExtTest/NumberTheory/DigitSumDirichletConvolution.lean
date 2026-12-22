/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DigitSumDirichletConvolution
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.NumberTheory.DigitSumDirichletConvolution` -/

namespace MathlibExtTest.NumberTheory.DigitSumDirichletConvolution

open MetaMathlibExt Real

-- The reciprocal digit sum in base ten up to `x = 10`.
example : ∑ n ∈ Finset.Icc 1 ⌊(10 : ℝ)⌋₊, ((Nat.digits 10 n).sum : ℝ) / n =
    ((10 : ℕ) - 1 : ℝ) * log 10 ^ 2 / (4 * log (10 : ℕ)) +
      ((10 : ℕ) - 1 : ℝ) * log 10 / (2 * log (10 : ℕ)) +
      trollopeDelangeFluctuation 10 (log 10 / log (10 : ℕ)) + digitSumFluctuationIntegral 10 10 +
      digitSumRemainder 10 10 / 10 + digitSumRemainderIntegral 10 10 :=
  (digitSum_reciprocal_sums_eq 10 (by norm_num) 10 (by norm_num)).1

-- The logarithmically weighted reciprocal digit sum in base three up to `x = 5 / 2`.
example : ∑ n ∈ Finset.Icc 1 ⌊(5 / 2 : ℝ)⌋₊, ((Nat.digits 3 n).sum : ℝ) * log n / n =
    ((3 : ℕ) - 1 : ℝ) * log (5 / 2) ^ 3 / (6 * log (3 : ℕ)) +
      ((3 : ℕ) - 1 : ℝ) * log (5 / 2) ^ 2 / (4 * log (3 : ℕ)) +
      log (5 / 2) * trollopeDelangeFluctuation 3 (log (5 / 2) / log (3 : ℕ)) +
      (log (5 / 2) - 1) * digitSumFluctuationIntegral 3 (5 / 2) -
      digitSumFluctuationDoubleIntegral 3 (5 / 2) +
      digitSumRemainder 3 (5 / 2) * log (5 / 2) / (5 / 2) +
      (log (5 / 2) - 1) * digitSumRemainderIntegral 3 (5 / 2) -
      digitSumRemainderDoubleIntegral 3 (5 / 2) :=
  (digitSum_reciprocal_sums_eq 3 (by norm_num) (5 / 2) (by norm_num)).2

-- At `x = 1` the first formula pins down the fluctuation at `0` against the remainder at `1`.
example : trollopeDelangeFluctuation 2 0 + digitSumRemainder 2 1 = 1 := by
  have h := (digitSum_reciprocal_sums_eq 2 le_rfl 1 le_rfl).1
  simp [digitSumFluctuationIntegral_one, digitSumRemainderIntegral_one] at h
  linarith

-- At `x = 1` both sides of the second formula vanish.
example : ∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, ((Nat.digits 7 n).sum : ℝ) * log n / n = 0 := by
  rw [(digitSum_reciprocal_sums_eq 7 (by norm_num) 1 le_rfl).2]
  simp [digitSumFluctuationIntegral_one, digitSumFluctuationDoubleIntegral_one,
    digitSumRemainderIntegral_one, digitSumRemainderDoubleIntegral_one]

end MathlibExtTest.NumberTheory.DigitSumDirichletConvolution
