/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Analytic.RectilinearContourKernelTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for `WantedExt.Combinatorics.rectilinearContourKernelTail`

Exercises the theorem on concrete angles and positive, zero, and negative exponents `c`, and
checks sharpness of `φ < π / 2` (at `φ = π / 2` the integrand becomes `t^c` and diverges past
`n^(-2)`) and necessity of the `∀ᶠ n in atTop` quantifier (at `n = 1`, `c = -3/4`).
-/

open Filter

namespace MathlibExtTest.Combinatorics.Analytic.RectilinearContourKernelTailTests

/-- Concrete case `φ = π / 3`, `c = 0`, `E = 1 / 4`. -/
example :
    ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in (Real.log n) ^ 2..(1 / 4 : ℝ) * n,
        t ^ (0 : ℝ) * (1 + t * Real.cos (Real.pi / 3) / n) ^ (-(n : ℤ))) <
          (n : ℝ) ^ (-2 : ℤ) := by
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have h := WantedExt.Combinatorics.rectilinearContourKernelTail
    (Real.pi / 3) 0 (1 / 4) (by positivity) (by linarith [Real.pi_pos])
    (by norm_num) (by rw [hcos]; norm_num)
  exact eventually_atTop.mp h

/-- Concrete case with positive exponent `c = 3`, `φ = π / 4`, `E = 1 / 8`. -/
example :
    ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in (Real.log n) ^ 2..(1 / 8 : ℝ) * n,
        t ^ (3 : ℝ) * (1 + t * Real.cos (Real.pi / 4) / n) ^ (-(n : ℤ))) <
          (n : ℝ) ^ (-2 : ℤ) := by
  have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hE' : (1 / 8 : ℝ) < 1 / (4 * Real.cos (Real.pi / 4)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact eventually_atTop.mp (WantedExt.Combinatorics.rectilinearContourKernelTail
    (Real.pi / 4) 3 (1 / 8) (by positivity) (by linarith [Real.pi_pos])
    (by norm_num) hE')

/-- Concrete case with negative exponent `c = -2`, `φ = π / 6`, `E = 1 / 8`. -/
example :
    ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in (Real.log n) ^ 2..(1 / 8 : ℝ) * n,
        t ^ (-2 : ℝ) * (1 + t * Real.cos (Real.pi / 6) / n) ^ (-(n : ℤ))) <
          (n : ℝ) ^ (-2 : ℤ) := by
  have hcos_le : Real.cos (Real.pi / 6) ≤ 1 := Real.cos_le_one _
  have hcos_pos : 0 < Real.cos (Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hE' : (1 / 8 : ℝ) < 1 / (4 * Real.cos (Real.pi / 6)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact eventually_atTop.mp (WantedExt.Combinatorics.rectilinearContourKernelTail
    (Real.pi / 6) (-2) (1 / 8) (by positivity) (by linarith [Real.pi_pos])
    (by norm_num) hE')

/-- Sharpness of `φ < π / 2`: at `φ = π / 2`, `c = 0`, `E = 1 / 4`, the integrand is identically
`1` and the integral equals `n / 4 - (log n)^2`, which exceeds `n^(-2)` for all large `n`. -/
example :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-2 : ℤ) <
        ∫ t in (Real.log n) ^ 2..(1 / 4 : ℝ) * n,
          t ^ (0 : ℝ) * (1 + t * Real.cos (Real.pi / 2) / n) ^ (-(n : ℤ)) := by
  have hlog_ev : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 ≤ (1 / 8 : ℝ) * n := by
    have ht : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (128 : ℝ) ^ 2 ≤ (n : ℝ) := by
      refine Filter.Eventually.and (eventually_ge_atTop 1) ?_
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((128 : ℝ) ^ 2)
    filter_upwards [ht] with n ⟨hn1, hn2⟩
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hq := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 4))
    rw [Real.log_rpow hpos] at hq
    have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have h1 : (Real.log n) ^ 2 ≤ 16 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
    have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
      norm_num
    have hsqrt : (128 : ℝ) ≤ Real.sqrt n := by
      rw [show (128 : ℝ) = Real.sqrt ((128 : ℝ) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt hn2
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hpos.le
    have h2 : 16 * Real.sqrt n ≤ (1 / 8 : ℝ) * n := by
      calc 16 * Real.sqrt n
          = (1 / 8 : ℝ) * (128 * Real.sqrt n) := by ring
        _ ≤ (1 / 8 : ℝ) * (Real.sqrt n * Real.sqrt n) := by gcongr
        _ = (1 / 8 : ℝ) * n := by rw [hsq]
    linarith [hpow ▸ h1, h2]
  filter_upwards [hlog_ev, eventually_ge_atTop 4] with n hle hn4
  have hval : (∫ t in (Real.log n) ^ 2..(1 / 4 : ℝ) * n,
      t ^ (0 : ℝ) * (1 + t * Real.cos (Real.pi / 2) / n) ^ (-(n : ℤ))) =
        (1 / 4 : ℝ) * n - (Real.log n) ^ 2 := by
    simp [Real.cos_pi_div_two]
  rw [hval]
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hinv : (n : ℝ) ^ (-2 : ℤ) ≤ 1 / 16 := by
    rw [show (n : ℝ) ^ (-2 : ℤ) = ((n : ℝ) ^ 2)⁻¹ by norm_num [zpow_neg]]
    have hsq : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  linarith

/-- Necessity of `∀ᶠ n in atTop`: at `n = 1` with `φ = π / 3`, `c = -3/4`, `E = 1 / 4`, the
integral exceeds `1 = 1^(-2)`. -/
example :
    ((1 : ℕ) : ℝ) ^ (-2 : ℤ) <
      ∫ t in (Real.log (1 : ℕ)) ^ 2..(1 / 4 : ℝ) * (1 : ℕ),
        t ^ (-3 / 4 : ℝ) *
          (1 + t * Real.cos (Real.pi / 3) / (1 : ℕ)) ^ (-((1 : ℕ) : ℤ)) := by
  simp only [Nat.cast_one, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), mul_one,
    Real.cos_pi_div_three, div_one, zpow_neg, zpow_one, one_zpow]
  have hint_rpow : IntervalIntegrable (fun t : ℝ => (8 / 9 : ℝ) * t ^ (-3 / 4 : ℝ))
      MeasureTheory.volume 0 (1 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -3 / 4)).const_mul _
  have hmono :
      (∫ t in (0 : ℝ)..(1 / 4), (8 / 9 : ℝ) * t ^ (-3 / 4 : ℝ)) ≤
        ∫ t in (0 : ℝ)..(1 / 4), t ^ (-3 / 4 : ℝ) * (1 + t * (1 / 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_rpow ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ => (1 + t * (1 / 2))⁻¹) (Set.Icc 0 (1 / 4)) := by
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        have hpos : 1 + t * (1 / 2) ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpos
      exact (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -3 / 4)).mul_continuousOn
          (by rwa [Set.uIcc_of_le (by norm_num)])
    · intro t ht
      have ht_nn : 0 ≤ t ^ (-3 / 4 : ℝ) := Real.rpow_nonneg ht.1 _
      have hpos : 0 < 1 + t * (1 / 2) := by linarith [ht.1]
      have hinv : (8 / 9 : ℝ) ≤ (1 + t * (1 / 2))⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hpos]
        linarith [ht.2]
      calc (8 / 9 : ℝ) * t ^ (-3 / 4 : ℝ)
          = t ^ (-3 / 4 : ℝ) * (8 / 9) := mul_comm _ _
        _ ≤ t ^ (-3 / 4 : ℝ) * (1 + t * (1 / 2))⁻¹ := mul_le_mul_of_nonneg_left hinv ht_nn
  have hval : (∫ t in (0 : ℝ)..(1 / 4), (8 / 9 : ℝ) * t ^ (-3 / 4 : ℝ)) =
      (32 / 9 : ℝ) * ((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4))]
    norm_num
    ring
  have hgt1 : (1 : ℝ) < (32 / 9 : ℝ) * ((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hp : ((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
    have hgt : (1 / 2 : ℝ) < (1 / 4 : ℝ) ^ ((1 : ℝ) / 4) := by
      by_contra hle
      push Not at hle
      have hsq : ((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      have h4 : (((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 ≤
          ((1 / 2 : ℝ) ^ 2) ^ 2 := by nlinarith
      have hpow : (((1 / 4 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 = (1 / 4 : ℝ) := by
        rw [← pow_mul, hp]
      norm_num [hpow] at h4
    linarith
  linarith

end MathlibExtTest.Combinatorics.Analytic.RectilinearContourKernelTailTests
