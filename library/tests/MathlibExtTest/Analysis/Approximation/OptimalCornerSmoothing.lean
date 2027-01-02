/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.OptimalCornerSmoothing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Abs

open Set Filter MathlibExt.CornerSmoothing
open scoped NNReal Topology

-- Below the saturation radius 1/2 the least error is strictly less than the global value 1/8.
example : IsLeast {e : ℝ | ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 2 (deriv g) ∧
    ∀ x : ℝ, |x| ≤ 1/4 → |g x - (|x|)| ≤ e} (3/32) := by
  convert least_interval_error 2 (by norm_num) (1/4) (by norm_num) using 1; norm_num

-- On the larger interval [-3,3] the sharp error has reached its whole-line value.
example : IsLeast {e : ℝ | ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 2 (deriv g) ∧
    ∀ x : ℝ, |x| ≤ 3 → |g x - (|x|)| ≤ e} (1/8) := by
  convert least_interval_error 2 (by norm_num) 3 (by norm_num) using 1; norm_num

-- A singleton interval has zero least error, even under the same slope-change restriction.
example : IsLeast {e : ℝ | ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 2 (deriv g) ∧
    ∀ x : ℝ, |x| ≤ 0 → |g x - (|x|)| ≤ e} 0 := by
  convert least_interval_error 2 (by norm_num) 0 (by norm_num) using 1; norm_num

-- On the line a derivative with Lipschitz constant four precludes an error below 1/16.
example (g : ℝ → ℝ) (hd : Differentiable ℝ g) (hl : LipschitzWith 4 (deriv g)) {e : ℝ}
    (h : ∀ x, |g x - (|x|)| ≤ e) : 1/16 ≤ e := by
  have H := (least_global_error 4 (by norm_num)).2 (show e ∈ _ from ⟨g, hd, hl, h⟩)
  norm_num at H ⊢; exact H

-- Three scalar errors pin down the value at a fourth point not among the samples.
example (g : ℝ → ℝ) (hd : Differentiable ℝ g) (hl : LipschitzWith 2 (deriv g))
    (hz : |g 0| ≤ 1/8) (hp : |g (1/2) - 1/2| ≤ 1/8) (hn : |g (-(1/2)) - 1/2| ≤ 1/8) :
    g (1/4) = 3/16 := by
  have H := rigidity_of_three_contacts (r := 1/2) (by norm_num) hd hl
  norm_num at H; convert H hz hp hn (1/4) (by norm_num) using 1; norm_num

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.1, p. 243 asks for a nondifferentiable
-- uniform limit on [-1,1]. Here the witnesses work on the line with the optimal global error for
-- each Lipschitz bound on the derivative. No differentiability of the limit is inferred.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Differentiable ℝ (f n)) ∧
    (∀ n : ℕ, LipschitzWith ((n : ℝ≥0)+1) (deriv (f n))) ∧
    TendstoUniformly f (fun x ↦ |x|) atTop ∧ ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
  have H (n : ℕ) := (least_global_error ((n : ℝ≥0)+1) (by positivity)).1
  choose f hd hl he using H
  refine ⟨f, hd, hl, ?_, not_differentiableAt_abs_zero⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [Real.dist_eq, abs_sub_comm]
  have Hn := he n x
  push_cast at Hn
  exact Hn.trans_lt ((one_div_le_one_div_of_le (by positivity) (by
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hN)
