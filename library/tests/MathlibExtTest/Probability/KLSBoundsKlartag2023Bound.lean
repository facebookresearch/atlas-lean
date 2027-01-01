/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsKlartag2023Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Consequences of Klartag's bound on the KLS constant

We specialize the bound to the dimensions `2 ^ k`, deduce a logarithmic bound for the smooth
Poincaré constants of isotropic log-concave laws, compare the bound with every positive power of
the dimension, and test the constant on the standard Gaussian law of the plane.
-/

open MeasureTheory Filter MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell

namespace MathlibExtTest.Probability.KLSBoundsKlartag2023Bound

-- In dimension `2 ^ k` the bound grows like the square root of `k`.
example : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    dimensionalKlsConstant (2 ^ k) ≤ ENNReal.ofReal (C * Real.sqrt k) := by
  obtain ⟨C, hC, h⟩ := klartag2023_bound
  refine ⟨C * Real.sqrt (Real.log 2), by positivity, fun k hk => ?_⟩
  have hk' := h (2 ^ k) (Nat.le_self_pow (by omega) 2)
  rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.sqrt_mul (Nat.cast_nonneg k),
    mul_comm (Real.sqrt k), ← mul_assoc] at hk'

-- With Cheeger's inequality, the smooth Poincaré constant is at most logarithmic.
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
    IsIsotropicLogConcave μ → smoothPoincareConstant μ ≤ ENNReal.ofReal (C * Real.log n) := by
  obtain ⟨C, hC, h⟩ := klartag2023_bound
  refine ⟨4 * C ^ 2, by positivity, fun n hn μ hμ => ?_⟩
  have hψ := (inverseCheegerConstant_le_dimensional hμ).trans (h n hn)
  refine (poincare_cheeger_upper_bound hμ).trans
    ((mul_le_mul_right (pow_le_pow_left₀ bot_le hψ 2) 4).trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), mul_pow, Real.sq_sqrt (Real.log_natCast_nonneg n),
    mul_assoc]

-- The bound is eventually below every positive power of the dimension.
example {a : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    dimensionalKlsConstant n ≤ ENNReal.ofReal ((n : ℝ) ^ a) := by
  obtain ⟨C, hC, h⟩ := klartag2023_bound
  have hlog := (isLittleO_log_rpow_atTop (by positivity : 0 < 2 * a)).bound
    (by positivity : 0 < (C ^ 2)⁻¹)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hlog]
    with n hn hle
  refine (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn₀ : (0 : ℝ) < n := by positivity
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), two_mul, Real.rpow_add hn₀] at hle
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.log_natCast_nonneg n), sq ((n : ℝ) ^ a)]
  linarith

-- The standard Gaussian law of the plane bounds every admissible constant below.
example : ∀ C : ℝ, 0 < C → (∀ n : ℕ, 2 ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.sqrt (Real.log n))) →
    Real.sqrt (Real.pi / 2) ≤ C * Real.sqrt (Real.log 2) := by
  intro C hC h
  have hγ := (inverseCheegerConstant_le_dimensional
    (stdGaussian_isotropic_variance 2 two_pos).1).trans (h 2 le_rfl)
  rw [stdGaussian_inverseCheeger 2 two_pos] at hγ
  simpa using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hγ

end MathlibExtTest.Probability.KLSBoundsKlartag2023Bound
