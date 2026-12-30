/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.PowerAsymptotic

open Filter MetaMathlibExt Polynomial

-- Check the endpoint k = 5.
example : ∃ P : ℝ[X], ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ 5 - x * P.eval (Real.log x))
      =O[atTop] fun x => x ^ (1 + 2 * ε - 42 / (13 * 2 ^ 5 - 9)) :=
  sum_gcdSumMean_pow_asymptotic 5 le_rfl

-- Check the quantifier order and exponent of the requested statement.
example (k : ℕ) (hk : 5 ≤ k) : ∃ P : ℝ[X], ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ k - x * P.eval (Real.log x))
      =O[atTop] fun x => x ^ (1 + 2 * ε - 42 / (13 * 2 ^ k - 9)) :=
  sum_gcdSumMean_pow_asymptotic k hk

-- Taking ε = 11/995 gives an error of order x^(4/5) for the fourth moment.
example : ∃ P : ℝ[X],
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gcdSumMean n ^ 4 - x * P.eval (Real.log x))
      =O[atTop] fun x => x ^ (4 / 5 : ℝ) := by
  obtain ⟨P, hP⟩ := sum_gcdSumMean_pow_four_asymptotic
  rw [show (4 / 5 : ℝ) = 157 / 199 + 11 / 995 by norm_num]
  exact ⟨P, hP (11 / 995) (by norm_num)⟩
