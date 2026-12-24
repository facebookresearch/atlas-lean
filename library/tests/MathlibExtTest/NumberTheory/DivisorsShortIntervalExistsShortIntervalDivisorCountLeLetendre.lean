/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeLetendre
import Mathlib.Tactic.NormNum

/-! # Tests for Letendre's bound for divisors in short intervals -/

namespace MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeLetendre

open MetaMathlibExt

-- At θ = 1/2 and η = 1/4 = θ ^ 2 the saving exponent is 1, so Theorem 1 bounds the count of
-- divisors in `[√n, √n + n ^ (1/4)]` by `4 C V(n) log τ(n)`.
example : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    (shortIntervalDivisorCount n ((n : ℝ) ^ (1 / 2 : ℝ)) ((n : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤
      C * (4 * ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card)) := by
  obtain ⟨C, hC⟩ := exists_shortIntervalDivisorCount_le_letendre
  refine ⟨C, fun n hn => ?_⟩
  have h := hC (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) n hn
  rw [letendreXi_of_le_sq (by norm_num), sub_self, Real.rpow_zero, mul_one] at h
  have hc : ((n.primeFactors.sup n.factorization : ℕ) : ℝ) * Real.log n.divisors.card /
      ((1 / 2 : ℝ) * (1 - 1 / 2)) =
      4 * ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card) := by ring
  rwa [hc] at h

-- At θ = 1/2 and η = 3/8 the saving exponent is `4 (θ - η) = 1/2`, so Theorem 1 saves a factor
-- `τ(n) ^ (1/2)` on the count of divisors in `[√n, √n + n ^ (3/8)]`.
example : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    (shortIntervalDivisorCount n ((n : ℝ) ^ (1 / 2 : ℝ)) ((n : ℝ) ^ (3 / 8 : ℝ)) : ℝ) ≤
      C * (n.divisors.card : ℝ) ^ (1 / 2 : ℝ) *
        (4 * ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card)) := by
  obtain ⟨C, hC⟩ := exists_shortIntervalDivisorCount_le_letendre
  refine ⟨C, fun n hn => ?_⟩
  have h := hC (1 / 2) (3 / 8) (by norm_num) (by norm_num) (by norm_num) n hn
  have hξ : letendreXi (1 / 2) (3 / 8) = 1 / 2 := by
    rw [letendreXi_of_small_theta_large_eta (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hc : ((n.primeFactors.sup n.factorization : ℕ) : ℝ) * Real.log n.divisors.card /
      ((1 / 2 : ℝ) * (1 - 1 / 2)) =
      4 * ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card) := by ring
  rw [hξ, hc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h

-- At θ = 1/2 and η = 3/8, Corollary 1 saves a factor `τ(n) ^ (1/4)` and needs only
-- `√(log τ(n))`.
example : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    (shortIntervalDivisorCount n ((n : ℝ) ^ (1 / 2 : ℝ)) ((n : ℝ) ^ (3 / 8 : ℝ)) : ℝ) ≤
      C * (n.divisors.card : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (4 * Real.log n.divisors.card) := by
  obtain ⟨C, hC⟩ := exists_shortIntervalDivisorCount_le_sqrt_letendre
  refine ⟨C, fun n hn => ?_⟩
  have h := hC (1 / 2) (3 / 8) (by norm_num) (by norm_num) (by norm_num) n hn
  have hξ : letendreXi (1 / 2) (3 / 8) = 1 / 2 := by
    rw [letendreXi_of_small_theta_large_eta (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hc : Real.log n.divisors.card / ((1 / 2 : ℝ) * (1 - 1 / 2)) =
      4 * Real.log n.divisors.card := by ring
  rw [hξ, show (1 : ℝ) - 1 / 2 / 2 = 3 / 4 by norm_num, hc] at h
  exact h

end MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeLetendre
