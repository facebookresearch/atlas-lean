/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RankingAccuracy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum

/-!
# Tests for the ranking accuracy of the KL-regularized optimal policy

* If the reference gives the worse answer six times the weight of the better one and the rewards
  differ by $2$, the optimal policy ranks the pair by the reward at $\beta = 1$.
* With the same pair, it ranks it against the reward at $\beta = 2$.

The examples assume rewards $r$, a reference policy positive at the two answers $y$ and $y'$ of a
prompt $x$ with $\pi_{\mathrm{ref}}(y')/\pi_{\mathrm{ref}}(y) = 6$, and $r(x, y) - r(x, y') = 2$.
-/

namespace CSLibExtTest.MachineLearning.RankingAccuracy

open Real Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.RankingAccuracy

variable {X Y : Type*} [Fintype Y]

/-- If the reference gives the worse answer six times the weight of the better one and the rewards
differ by $2$, the optimal policy ranks the pair by the reward at $\beta = 1$. -/
example (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (y y' : Y) (hy : 0 < (πref x y).toReal)
    (hy' : 0 < (πref x y').toReal) (h6 : (πref x y').toReal / (πref x y).toReal = 6)
    (h2 : r (x, y) - r (x, y') = 2) :
    (optimalPolicy r πref 1 x y').toReal < (optimalPolicy r πref 1 x y).toReal := by
  rw [optimalPolicy_lt_iff r πref one_pos x hy hy', h6, h2, one_mul]
  -- `e^2 ≥ (5/2)^2 > 6`, from `e ≥ 1 + 1 + 1/2`
  have he : (5 / 2 : ℝ) ≤ exp 1 := by
    have := quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    norm_num at this ⊢; linarith
  have h : (6 : ℝ) < exp 2 := by
    have : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith
  rw [← exp_lt_exp, exp_log (by norm_num)]
  exact h

/-- With the same pair, the optimal policy ranks it against the reward at $\beta = 2$. -/
example (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (y y' : Y) (hy : 0 < (πref x y).toReal)
    (hy' : 0 < (πref x y').toReal) (h6 : (πref x y').toReal / (πref x y).toReal = 6)
    (h2 : r (x, y) - r (x, y') = 2) :
    (optimalPolicy r πref 2 x y).toReal < (optimalPolicy r πref 2 x y').toReal := by
  rw [optimalPolicy_lt_iff r πref two_pos x hy' hy, ← inv_div, h6, log_inv]
  -- `e ≤ 4 < 6`, from `e^{-1/2} ≥ 1/2`
  have he : exp 1 ≤ 4 := by
    have h1 := add_one_le_exp (-1 / 2 : ℝ)
    have h2 : exp 1 = (exp (-1 / 2))⁻¹ ^ 2 := by
      rw [← exp_neg, ← exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (exp (-1 / 2))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (exp_pos _) two_pos]; linarith
    nlinarith [inv_pos.2 (exp_pos (-1 / 2 : ℝ))]
  have h : (1 : ℝ) < log 6 := by
    rw [← exp_lt_exp, exp_log (by norm_num)]; linarith
  linarith

end CSLibExtTest.MachineLearning.RankingAccuracy
