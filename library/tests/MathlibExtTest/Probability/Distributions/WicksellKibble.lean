/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.WicksellKibble
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NormNum

/-! # Controls for the Wicksell–Kibble ratio density -/

open Set ProbabilityTheory ProbabilityTheory.WicksellKibble

-- Shape one need not give a uniform density: unequal rates tilt the independent law.
example : ratioPDFReal 1 2 0 (1 / 4) = 32 / 25 := by
  rw [ratioPDFReal_zero_corr 1 (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num [betaPDFReal, beta, Real.Gamma_one, Real.Gamma_nat_eq_factorial]

-- Equal rates alone do not give a beta law: with positive correlation the midpoint rises.
example : ratioPDFReal 1 1 (3 / 4) (1 / 2) = 2 := by
  have hroot : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    norm_num [hroot]
  norm_num [ratioPDFReal, beta, Real.Gamma_one, Real.Gamma_nat_eq_factorial] at h ⊢

-- Endpoint values are zero even at a shape for which the density diverges on approach.
example (θ ρ : ℝ) : ratioPDFReal (1 / 2) θ ρ 0 = 0 ∧ ratioPDFReal (1 / 2) θ ρ 1 = 0 := by
  simp [ratioPDFReal]

-- The joint support excludes both axes: no value of the Bessel series at zero is needed.
example (α p q ρ x : ℝ) : jointPDF α p q ρ (x, 0) = 0 ∧ jointPDF α p q ρ (0, x) = 0 := by
  simp [jointPDF]

-- At this interior point the half-argument is 1/2 and the Bessel order is zero.
-- Its first term is 1, and the entire series is bounded above by ∑ (1/4)^k = 4/3.
-- An extra power of the half-argument would put even that upper bound below 1.
example : jointPDF 1 1 1 (1 / 4) (3 / 4, 3 / 4) ∈
    Icc (ENNReal.ofReal (4 / 3 * Real.exp (-2)))
      (ENNReal.ofReal (4 / 3 * Real.exp (-2) * (4 / 3))) := by
  let t (k : ℕ) := (1 / 4 : ℝ) ^ k / ((k.factorial : ℝ) * k.factorial)
  have ht (k : ℕ) : 0 ≤ t k := by dsimp [t]; positivity
  have hle (k : ℕ) : t k ≤ (1 / 4 : ℝ) ^ k := by
    have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hf hf)
  have hg := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hs := hg.of_nonneg_of_le ht hle
  have hlo : 1 ≤ ∑' k, t k := by simpa [t] using hs.le_tsum 0 (fun k _ ↦ ht k)
  have hhi := hs.tsum_le_tsum hle hg
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hhi
  norm_num at hhi
  have hroot : Real.sqrt (9 / 64) = 3 / 8 := by
    rw [show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow (k : ℕ) : (1 / 2 : ℝ) ^ (2 * (k : ℝ)) = (1 / 4 : ℝ) ^ k := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast_mul (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hc : 0 ≤ 4 / 3 * Real.exp (-2) := by positivity
  have lo := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlo hc)
  have hi := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hhi hc)
  have value : jointPDF 1 1 1 (1 / 4) (3 / 4, 3 / 4) =
      ENNReal.ofReal (4 / 3 * Real.exp (-2) * ∑' k, t k) := by
    norm_num [jointPDF, hroot, Real.Gamma_nat_eq_factorial, hpow, t, ← one_div]
  rw [value]
  exact ⟨by simpa only [mul_one] using lo, hi⟩

-- Unequal rates and unequal coordinates distinguish the two terms in the exponential.
example : jointPDF (1 / 2) 2 8 (1 / 2) (1 / 16, 1 / 32) =
    ENNReal.ofReal (128 / Real.pi * Real.exp (-(3 / 4)) * Real.cosh (1 / 2)) := by
  -- At shape 1/2, gamma duplication turns the Bessel terms into the terms of cosh.
  have term (k : ℕ) : (1 / 4 : ℝ) ^ (2 * (k : ℝ) + 1 / 2 - 1) /
      ((k.factorial : ℝ) * Real.Gamma (k + 1 / 2)) =
      (2 / Real.sqrt Real.pi) * ((1 / 2 : ℝ) ^ (2 * k) / (2 * k).factorial) := by
    have h := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1 / 2)
    rw [show (k : ℝ) + 1 / 2 + 1 / 2 = k + 1 by ring, Real.Gamma_nat_eq_factorial,
      show 2 * ((k : ℝ) + 1 / 2) = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial,
      show (1 : ℝ) - (((2 * k : ℕ) : ℝ) + 1) = -(((2 * k : ℕ) : ℝ)) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul] at h
    norm_num1 at h
    have hden : (k.factorial : ℝ) * Real.Gamma (k + 1 / 2) * (4 : ℝ) ^ k =
        ((2 * k).factorial : ℝ) * Real.sqrt Real.pi := by
      rw [mul_comm (k.factorial : ℝ), h]
      field_simp
    have hquarter : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [show 2 * (k : ℝ) + 1 / 2 - 1 = 2 * k + -(1 / 2) by ring,
      Real.rpow_add (by norm_num), hquarter, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_natCast_mul (by norm_num), Real.rpow_natCast]
    have hpow : ((1 / 4 : ℝ) ^ 2) ^ k * 4 ^ k = (1 / 2 : ℝ) ^ (2 * k) := by
      rw [← mul_pow, pow_mul]
      norm_num
    norm_cast
    rw [← hpow, div_mul_div_comm, mul_comm (Real.sqrt Real.pi), ← hden]
    field_simp
    norm_num
  have hroot : Real.sqrt (1 / 64) = 1 / 8 := by
    rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : (1 / 4096 : ℝ) ^ (-(1 / 4 : ℝ)) = 8 := by
    rw [Real.rpow_neg (by norm_num), show (1 / 4096 : ℝ) = (1 / 8) ^ 4 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsum := tsum_congr (L := .unconditional ℕ) term
  rw [tsum_mul_left, ← Real.cosh_eq_tsum] at hsum
  unfold jointPDF
  norm_num [hroot, hp, hb, Real.Gamma_one_half_eq]
  rw [hsum]
  congr 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]

-- A nonpositive coordinate gives zero even when the other coordinate is strictly positive.
example {m u : ℝ} (h : m ≤ 0 ∨ u ≤ 0) (α p q ρ : ℝ) : jointPDF α p q ρ (m, u) = 0 := by
  rcases h with hm | hu <;> simp [jointPDF, not_lt.mpr ‹_›]
