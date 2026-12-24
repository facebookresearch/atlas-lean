/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumCatalanMulHarmonicDivFourPowMulBinom
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A half-integer specialization of the Catalan–harmonic series -/

open MetaMathlibExt

example :
    ∑' n : ℕ, (catalan n : ℂ) *
        (Complex.digamma (n + 1 / 2 + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (1 / 2 + (j : ℂ)) / j) =
      (Real.pi : ℂ) ^ 2 / 3 - 4 * Complex.log 2 ^ 2 := by
  have h := tsum_catalan_mul_harmonic_div_four_pow_mul_binom (z := 1 / 2) (by norm_num)
  have hh := (harmonic_nat_sub_half_values 1).1
  have hs := (harmonic_nat_sub_half_values 0).2.1
  rw [riemannZeta_two] at hs
  simp only [Nat.cast_one, Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, div_one] at hh
  simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, mul_zero] at hs
  have hs' :
      ∑' j : ℕ, (1 / ((j : ℂ) + 1 / 2) ^ 2 - 1 / ((j : ℂ) + 1 / 2 + 1 / 2) ^ 2) =
        (Real.pi : ℂ) ^ 2 / 3 := by
    calc
      _ = -(∑' j : ℕ, (1 / ((j : ℂ) + 1) ^ 2 - 1 / ((j : ℂ) + 1 / 2) ^ 2)) := by
        rw [← tsum_neg]
        exact tsum_congr fun j ↦ by ring
      _ = _ := by rw [hs]; ring
  rw [hs', show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    Complex.digamma_one, Complex.digamma_one_half,
    show (1 / 2 : ℂ) + 1 = 1 + 1 / 2 by ring, hh] at h
  linear_combination h
