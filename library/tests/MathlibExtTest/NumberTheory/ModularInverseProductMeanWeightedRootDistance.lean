/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularInverseProductMeanWeightedRootDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Complex Finset

-- For n = 4 and d = 2, precisely 1 and 3 contribute. Both roots are −1 and both gcds are 1.
private theorem sum_four_two :
    (∑ k ∈ Icc 1 (4 - 1 : ℕ) with ¬ (4 / 2 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 4 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (4 / 2 : ℕ))‖) =
      1 := by
  have hset : ((Icc 1 (4 - 1 : ℕ)).filter fun k ↦ ¬ (4 / 2 : ℕ) ∣ k) =
      ({1, 3} : Finset ℕ) := by decide
  have h1 : 2 * (Real.pi : ℂ) * I * (-(1 : ℕ) : ℂ) / (4 / 2 : ℕ) =
      -((Real.pi : ℂ) * I) := by norm_num; ring
  have h3 : 2 * (Real.pi : ℂ) * I * (-(3 : ℕ) : ℂ) / (4 / 2 : ℕ) =
      (↑(3 : ℕ) : ℂ) * -((Real.pi : ℂ) * I) := by norm_num; ring
  have hnorm : ‖(1 : ℂ) - (-1)‖ = 2 := by
    rw [show (1 : ℂ) - (-1) = (↑(2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [hset, sum_insert (by decide), sum_singleton, h1, h3, exp_nat_mul,
    exp_neg_pi_mul_I]
  have hpow : (-1 : ℂ) ^ 3 = -1 := by norm_num
  rw [hpow, hnorm]
  norm_num [show Nat.gcd 4 3 = 1 by decide]

-- Independently evaluate the bound using the full divisor set of 4, then compare it with 1.
private theorem bound_four :
    1 ≤ 1 / 2 * Real.sqrt (4 : ℕ) * (∑ δ ∈ (4 : ℕ).divisors, Real.sqrt δ) *
      Real.log (Real.exp 1 * (4 : ℕ)) := by
  have hset : (4 : ℕ).divisors = ({1, 2, 4} : Finset ℕ) := by decide
  rw [hset, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have hs : Real.sqrt (4 : ℕ) = 2 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  have hlog : 1 ≤ Real.log (Real.exp 1 * (4 : ℕ)) := by
    rw [Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (4 : ℕ) by norm_num)]
  rw [hs]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one]
  calc
    _ ≤ (1 / 2 * 2 * (1 + (Real.sqrt 2 + 2))) * 1 := by
      linarith [Real.sqrt_nonneg 2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

example :
    ∑ k ∈ Icc 1 (4 - 1 : ℕ) with ¬ (4 / 2 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 4 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (4 / 2 : ℕ))‖ ≤
      1 / 2 * Real.sqrt (4 : ℕ) * (∑ δ ∈ (4 : ℕ).divisors, Real.sqrt δ) *
        Real.log (Real.exp 1 * (4 : ℕ)) := by
  rw [sum_four_two]
  exact bound_four

-- For n = 6 and d = 3, the indices are 1, 3, and 5; the middle gcd is 3.
private theorem sum_six_three :
    (∑ k ∈ Icc 1 (6 - 1 : ℕ) with ¬ (6 / 3 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 6 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (6 / 3 : ℕ))‖) =
      1 + Real.sqrt 3 / 2 := by
  have hset : ((Icc 1 (6 - 1 : ℕ)).filter fun k ↦ ¬ (6 / 3 : ℕ) ∣ k) =
      ({1, 3, 5} : Finset ℕ) := by decide
  have hnorm (k : ℕ) (hk : (-1 : ℂ) ^ k = -1) :
      ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (6 / 3 : ℕ))‖ = 2 := by
    have harg : 2 * (Real.pi : ℂ) * I * (-(k : ℂ)) / (6 / 3 : ℕ) =
        (k : ℂ) * -((Real.pi : ℂ) * I) := by norm_num; ring
    rw [harg, exp_nat_mul, exp_neg_pi_mul_I, hk,
      show (1 : ℂ) - (-1) = (↑(2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [hset, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    hnorm 1 (by norm_num), hnorm 3 (by norm_num), hnorm 5 (by norm_num)]
  norm_num [show Nat.gcd 6 3 = 3 by decide, show Nat.gcd 6 5 = 1 by decide]
  ring

-- Check the bound directly from the divisors of 6, without using Lemma 7.
example :
    ∑ k ∈ Icc 1 (6 - 1 : ℕ) with ¬ (6 / 3 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 6 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (6 / 3 : ℕ))‖ ≤
      1 / 2 * Real.sqrt (6 : ℕ) * (∑ δ ∈ (6 : ℕ).divisors, Real.sqrt δ) *
        Real.log (Real.exp 1 * (6 : ℕ)) := by
  have hset : (6 : ℕ).divisors = ({1, 2, 3, 6} : Finset ℕ) := by decide
  have hs : 2 ≤ Real.sqrt (6 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hlog : 1 ≤ Real.log (Real.exp 1 * (6 : ℕ)) := by
    rw [Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (6 : ℕ) by norm_num)]
  rw [sum_six_three, hset, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one]
  calc
    _ ≤ 1 + (Real.sqrt 2 + (Real.sqrt 3 + Real.sqrt 6)) := by
      linarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.sqrt_nonneg 6]
    _ ≤ 1 / 2 * Real.sqrt 6 * (1 + (Real.sqrt 2 + (Real.sqrt 3 + Real.sqrt 6))) := by
      nth_rw 1 [← one_mul (1 + (Real.sqrt 2 + (Real.sqrt 3 + Real.sqrt 6)))]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog

-- For d = n, the test enumerates the filtered set and finds no indices at all.
example :
    (∑ k ∈ Icc 1 (4 - 1 : ℕ) with ¬ (4 / 4 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 4 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (4 / 4 : ℕ))‖) =
      0 := by
  have hset : ((Icc 1 (4 - 1 : ℕ)).filter fun k ↦ ¬ (4 / 4 : ℕ) ∣ k) = ∅ := by decide
  rw [hset, sum_empty]

example :
    ∑ k ∈ Icc 1 (4 - 1 : ℕ) with ¬ (4 / 2 : ℕ) ∣ k,
        Real.sqrt (Nat.gcd 4 k) / ‖1 - exp (2 * Real.pi * I * (-(k : ℂ)) / (4 / 2 : ℕ))‖ ≤
      1 / 2 * Real.sqrt (4 : ℕ) * (∑ δ ∈ (4 : ℕ).divisors, Real.sqrt δ) *
        Real.log (Real.exp 1 * (4 : ℕ)) :=
  MetaMathlibExt.sum_sqrt_gcd_div_norm_one_sub_additive_character (by decide) (by decide)
