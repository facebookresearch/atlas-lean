/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TrinomialBinet
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset Polynomial MetaMathlibExt

-- These numerical regressions compute the weighted sums from the exposed coefficient definition,
-- independently of the Binet theorem. At n = 4 the three terms are 256, 288, and 108.
example :
    ∑ k ∈ range (2 * 4 / 3 + 1),
      (trinomialCoefficient (4 - k) k : ℂ) * (2 : ℂ) ^ (2 * 4 - 3 * k) * (3 : ℂ) ^ k = 652 := by
  norm_num [sum_range_succ, trinomialCoefficient, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_add, coeff_one, coeff_X]

-- At w = 0 the endpoint k = 2 is the only term left (the exponent on w is zero).
example :
    ∑ k ∈ range (2 * 3 / 3 + 1),
      (trinomialCoefficient (3 - k) k : ℂ) * (0 : ℂ) ^ (2 * 3 - 3 * k) * (3 : ℂ) ^ k = 9 := by
  norm_num [sum_range_succ, trinomialCoefficient, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_add, coeff_one, coeff_X]

example :
    ∑ k ∈ range (2 * 4 / 3 + 1),
      (trinomialCoefficient (4 - k) k : ℂ) * (2 : ℂ) ^ (2 * 4 - 3 * k) * (0 : ℂ) ^ k = 256 := by
  norm_num [sum_range_succ, trinomialCoefficient, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_add, coeff_one, coeff_X]

/-!
The theorem also applies when the transformed roots collide. The client below uses
`(z, w) = (0, 1)` and the three distinct original roots `1`, `b`, and `c`, where
`b` and `c` are the nonreal roots of `X^2 - X + 1`.
-/
example (n : ℕ) : ∃ b c : ℂ, b ≠ c ∧
    1 - b + b ^ 2 = 0 ∧ 1 - c + c ^ 2 = 0 ∧
    (∑ k ∈ range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℂ) * (1 : ℂ) ^ (2 * n - 3 * k) * (0 : ℂ) ^ k) =
      (1 - 1 * 1 + 1 ^ 2 : ℂ) ^ (n + 1) / ((1 - b) * (1 - c)) +
        (1 - b + b ^ 2) ^ (n + 1) / ((b - 1) * (b - c)) +
        (1 - c + c ^ 2) ^ (n + 1) / ((c - 1) * (c - b)) := by
  let s : ℂ := (Real.sqrt 3 : ℝ)
  have hs' : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 3 := by
    dsimp [s]
    exact_mod_cast hs'
  let b := (1 + s * Complex.I) / 2
  let c := (1 - s * Complex.I) / 2
  have hsum : b + c = 1 := by dsimp [b, c]; ring
  have hprod : b * c = 1 := by
    dsimp [b, c]
    linear_combination -(s ^ 2 / 4) * Complex.I_sq + hs / 4
  have hb : 1 ≠ b := by
    intro h
    rw [← h] at hsum hprod
    have hzero : (1 : ℂ) = 0 := by linear_combination hsum - hprod
    exact one_ne_zero hzero
  have hc : 1 ≠ c := by
    intro h
    rw [← h] at hsum hprod
    have hzero : (1 : ℂ) = 0 := by linear_combination hsum - hprod
    exact one_ne_zero hzero
  have hbc : b ≠ c := by
    intro h
    have hc' : c = 1 / 2 := by rw [h] at hsum; linear_combination hsum / 2
    rw [h, hc'] at hprod
    norm_num at hprod
  have hb0 : 1 - b + b ^ 2 = 0 := by linear_combination b * hsum - hprod
  have hc0 : 1 - c + c ^ 2 = 0 := by linear_combination c * hsum - hprod
  refine ⟨b, c, hbc, hb0, hc0, ?_⟩
  simpa only [one_mul, mul_one, one_pow] using
    sum_trinomialCoefficient_diagonal_binet 0 1 1 b c
      (by linear_combination hsum) (by linear_combination hsum + hprod)
      (by linear_combination hprod) hb hc hbc n

-- The n/(n-k) factor distinguishes these from the preceding unweighted regressions.
example :
    ∑ k ∈ range (2 * 4 / 3 + 1),
      (trinomialCoefficient (4 - k) k : ℂ) * 4 / (4 - k : ℕ) *
        (2 : ℂ) ^ (2 * 4 - 3 * k) * (3 : ℂ) ^ k = 856 := by
  norm_num [sum_range_succ, trinomialCoefficient, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_add, coeff_one, coeff_X]

-- The endpoint at w = 0 contributes the factor 3/(3-2), not just z².
example :
    ∑ k ∈ range (2 * 3 / 3 + 1),
      (trinomialCoefficient (3 - k) k : ℂ) * 3 / (3 - k : ℕ) *
        (0 : ℂ) ^ (2 * 3 - 3 * k) * (3 : ℂ) ^ k = 27 := by
  norm_num [sum_range_succ, trinomialCoefficient, pow_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_add, coeff_one, coeff_X]

-- Corollary 35's zero-root specialization at n = 2.
example :
    ∑ k ∈ range (2 * 2 / 3 + 1),
      (trinomialCoefficient (2 - k) k : ℂ) * 2 / (2 - k : ℕ) *
        (1 : ℂ) ^ (2 * 2 - 3 * k) * (-1 : ℂ) ^ k = -1 := by
  have hpair : (0 : ℂ) * (1 + Complex.I) + 0 * (1 - Complex.I) +
      (1 + Complex.I) * (1 - Complex.I) = 2 := by
    linear_combination -Complex.I_sq
  have h := sum_trinomialCoefficient_diagonal_weighted_power_sum (-1) 1 0
    (1 + Complex.I) (1 - Complex.I) (by ring) (by simpa using hpair) (by norm_num) 2 (by decide)
  refine h.trans ?_
  have hb : (1 : ℂ) ^ 2 - 1 * (1 + Complex.I) + (1 + Complex.I) ^ 2 = Complex.I := by
    linear_combination Complex.I_sq
  have hc : (1 : ℂ) ^ 2 - 1 * (1 - Complex.I) + (1 - Complex.I) ^ 2 = -Complex.I := by
    linear_combination Complex.I_sq
  rw [hb, hc]
  norm_num [Complex.I_sq]
