/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRankBernoulliEuler

/-! # Small cases of the degenerate Bernoulli and Euler rank sums -/

open MetaMathlibExt Finset PowerSeries

private lemma choose_two (k : ℕ) : Ring.choose (2 : ℝ) k = (Nat.choose 2 k : ℝ) := by
  change Ring.choose ((2 : ℕ) : ℝ) k = _
  rw [Ring.choose_natCast]

example : (∑ k ∈ Icc 1 3,
    (-1 : ℝ) ^ k * degenerateBernoulli 2 k * degenerateHarmonicRank 2 2 3 (k - 1) /
      k.factorial) = -1 / 4 := by
  rw [(degenerateHarmonicRank_bernoulli_euler_sums (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 3)).1]
  norm_num [generalizedDegenerateHarmonic, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    sum_range_succ, choose_two, Nat.choose]

example : (∑ k ∈ Icc 1 3,
    (-1 : ℝ) ^ (k + 1) * degenerateEuler 2 k / k.factorial *
      degenerateHarmonicRank 2 2 3 (k - 1)) = -21 / 64 := by
  rw [(degenerateHarmonicRank_bernoulli_euler_sums (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 3)).2 (by norm_num)]
  norm_num

example : -degenerateBernoulli 2 1 * degenerateHarmonicRank 2 2 1 0 = -1 / 4 ∧
    degenerateEuler 2 1 * degenerateHarmonicRank 2 2 1 0 = -1 / 4 := by
  have h := degenerateHarmonicRank_bernoulli_euler_sums (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 1)
  have hb := h.1
  have he := h.2 (by norm_num)
  norm_num [Icc_self, generalizedDegenerateHarmonic, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, sum_range_succ, choose_two, Nat.choose] at hb
  norm_num [Icc_self] at he
  constructor
  · linarith only [hb]
  · simpa only [neg_div] using he

-- The Bernoulli identity still applies at `α = 1 / 2`.
example : -degenerateBernoulli 2 1 * degenerateHarmonicRank 2 (1 / 2) 1 0 = -1 := by
  have h := (degenerateHarmonicRank_bernoulli_euler_sums (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by decide : 1 ≤ 1)).1
  norm_num [Icc_self, generalizedDegenerateHarmonic, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, sum_range_succ, choose_two, Nat.choose] at h ⊢
  exact h

-- The unguarded Euler quotient would instead give zero, not the actual sum.
example : (∑ k ∈ Icc 1 1,
    (-1 : ℝ) ^ (k + 1) * degenerateEuler 2 k / k.factorial *
      degenerateHarmonicRank 2 (1 / 2) 1 (k - 1)) ≠
    ((((2 : ℝ) * (1 / 2)) ^ 1)⁻¹ - 1) / (2 * (1 / 2) - 1) := by
  have he : degenerateEuler 2 1 = -(1 / 2) := by
    let D := degenerateExpSeries 2 + 1
    have h₀ : constantCoeff D = 2 := by
      norm_num [D, constantCoeff_degenerateExpSeries]
    have h₁ : coeff 1 D = 1 := by
      norm_num [D, degenerateExpSeries, coeff_one, generalizedFallingFactorial]
    have h := congrArg (coeff 1) (PowerSeries.inv_mul_cancel D (by rw [h₀]; norm_num))
    rw [coeff_one_mul, constantCoeff_inv, h₀, h₁] at h
    norm_num [coeff_one] at h
    rw [degenerateEuler, coeff_C_mul]
    norm_num [Nat.factorial]
    change 2 * coeff 1 D⁻¹ = _
    linarith only [h]
  have hr : degenerateHarmonicRank 2 (1 / 2) 1 0 = 2 := by
    rw [degenerateHarmonicRank_zero_right]
    norm_num [generalizedDegenerateHarmonic, Icc_self, choose_two, Nat.choose]
  norm_num [Icc_self, he, hr]
