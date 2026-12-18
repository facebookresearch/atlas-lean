/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.UniformConvergenceExamples

open Filter Set Topology

-- At `x = 0` the terms are `1 / (n + 1)`.
example : Tendsto (fun n : ℕ ↦ Real.exp (0 / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  Real.tendsto_exp_div_nat_div_nat 0

-- Uniform convergence fails on the whole line, stated as a set-restricted convergence on `univ`.
example : ¬ TendstoUniformlyOn
    (fun (n : ℕ) (x : ℝ) ↦ Real.exp (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) 0 atTop univ := by
  rw [tendstoUniformlyOn_univ]; exact Real.not_tendstoUniformly_exp_div_nat_div_nat

-- On the unit interval the terms are eventually below `1 / 10` everywhere.
example : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
    Real.exp (x / ((n : ℝ) + 1)) / ((n : ℝ) + 1) < 1 / 10 := by
  have h := Metric.tendstoUniformlyOn_iff.mp Real.tendstoUniformlyOn_exp_div_nat_div_nat_Icc
    (1 / 10) (by norm_num)
  filter_upwards [h] with n hn x hx
  have := hn x hx
  rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_pos (by positivity)] at this

-- Uniform convergence is not preserved by products.
example : ∃ (f g : ℕ → ℝ → ℝ) (F G : ℝ → ℝ), TendstoUniformly f F atTop ∧
    TendstoUniformly g G atTop ∧
    ¬ TendstoUniformly (fun n x ↦ f n x * g n x) (fun x ↦ F x * G x) atTop :=
  Real.exists_tendstoUniformly_not_tendstoUniformly_mul
