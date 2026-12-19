/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Analytic.CauchyHadamardComplex

/-!
# Tests for the Cauchy–Hadamard formula

The zero series has radius `∞`, and the geometric coefficients `aₙ = 2ⁿ` give radius `1/2`.
-/

open Filter
open scoped NNReal ENNReal

-- The zero coefficients: for `n ≥ 1` the terms `|aₙ|^{1/n}` vanish, so `R⁻¹ = 0` and `R = ∞`.
example : (⨆ (r : ℝ≥0) (_ : BddAbove (Set.range fun n => ‖(0 : ℂ)‖ * (r : ℝ) ^ n)),
    (r : ℝ≥0∞)) = ∞ := by
  have h := Complex.limsup_nnnorm_rpow_one_div_eq_inv_iSup fun _ => (0 : ℂ)
  have hl : limsup (fun n : ℕ => ((‖(0 : ℂ)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop = 0 := by
    rw [← limsup_const (f := (atTop : Filter ℕ)) (0 : ℝ≥0∞)]
    apply limsup_congr
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp
    omega
  rw [hl] at h
  exact ENNReal.inv_eq_zero.1 h.symm

-- The geometric coefficients `aₙ = 2ⁿ`: for `n ≥ 1`, `|aₙ|^{1/n} = 2`, so `R⁻¹ = 2` and `R = 1/2`.
example : (⨆ (r : ℝ≥0) (_ : BddAbove (Set.range fun n => ‖(2 : ℂ) ^ n‖ * (r : ℝ) ^ n)),
    (r : ℝ≥0∞)) = 2⁻¹ := by
  have h := Complex.limsup_nnnorm_rpow_one_div_eq_inv_iSup fun n => (2 : ℂ) ^ n
  have hl : limsup (fun n : ℕ => ((‖(2 : ℂ) ^ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop = 2 := by
    rw [← limsup_const (f := (atTop : Filter ℕ)) (2 : ℝ≥0∞)]
    apply limsup_congr
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : ‖(2 : ℂ)‖₊ = 2 := by simp
    have hpow : ((2 : ℝ≥0) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega)), NNReal.rpow_one]
    rw [nnNorm_pow, h2, hpow]
    rfl
  rw [hl] at h
  rw [h, inv_inv]
