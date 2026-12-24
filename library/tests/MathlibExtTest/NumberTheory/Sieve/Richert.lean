/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.Richert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt.RichertSieve Real Finset

-- An exact upper endpoint is not charged; a smaller prime is.
example : 0 < primeCharge 5 3 ∧ primeCharge 5 5 = 0 := by
  refine ⟨(primeCharge_pos_iff (by norm_num) (by decide)).mpr (by norm_num), ?_⟩
  norm_num [primeCharge, (log_pos (by norm_num : 1 < (5 : ℝ))).ne']

-- The classical distinct-divisor formula still applies to a square at the excluded endpoint.
example : penalty 5 25 = 0 := by
  have hf : (25 : ℕ).primeFactors = {5} :=
    Nat.primeFactors_prime_pow (p := 5) (k := 2) (by decide) (by decide)
  have h := penalty_eq_sum_of_no_prime_square (n := 25) (z := 3) (y := 5)
    (by norm_num) (by norm_num [hf]) (by norm_num [hf])
  rw [h, hf, sum_filter, sum_singleton]
  norm_num

private theorem charge_two : primeCharge 4 2 = 1 / 2 := by
  have h₄ : log 4 = 2 * log 2 := calc
    _ = log ((2 : ℝ) ^ 2) := congrArg log (by norm_num)
    _ = _ := by exact_mod_cast log_pow (2 : ℝ) 2
  have h₂ := (log_pos (by norm_num : 1 < (2 : ℝ))).ne'
  have hr : log 2 / (2 * log 2) = 1 / 2 :=
    (div_eq_iff (mul_ne_zero (by norm_num) h₂)).mpr (by ring)
  norm_num [primeCharge, h₄, hr]

-- The strict positivity test is sharp: 8 has three factors, but weight exactly zero
-- for y = 4, R = 2, and budget 3/2. A distinct-prime charge would give a positive weight.
private theorem cube_at_threshold : weight 4 (3 / 2) 8 = 0 ∧
    (8 : ℕ).primeFactorsList.length = 3 := by
  have hf : (8 : ℕ).primeFactorsList = [2, 2, 2] := (by decide : Nat.Prime 2).primeFactorsList_pow 3
  norm_num [weight, penalty, hf, charge_two]

-- A two-member family attains the counting inequality, including the unit with its empty list.
example : (∑ n ∈ ({1, 8} : Finset ℕ), weight 4 (3 / 2) n) =
    ((({1, 8} : Finset ℕ).filter fun n => n.primeFactorsList.length ≤ 2).card : ℝ) := by
  have h₁ : weight 4 (3 / 2) 1 = 1 := by simp [weight, penalty]
  rw [natCast_card_filter]
  simp only [sum_insert (show (1 : ℕ) ∉ ({8} : Finset ℕ) by decide), sum_singleton,
    h₁, cube_at_threshold.1, cube_at_threshold.2]
  norm_num

#print axioms MetaMathlibExt.RichertSieve.primeCharge_pos_iff
#print axioms MetaMathlibExt.RichertSieve.penalty_eq_sum_of_no_prime_square
#print axioms MetaMathlibExt.RichertSieve.omega_sub_log_le_penalty
#print axioms MetaMathlibExt.RichertSieve.omega_le_of_weight_pos
#print axioms MetaMathlibExt.RichertSieve.sum_weight_le_card
