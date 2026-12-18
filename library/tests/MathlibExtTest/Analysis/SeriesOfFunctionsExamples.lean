/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SeriesOfFunctionsExamples

open Filter Set Topology

-- The dilated sines are eventually below `1 / 100` everywhere.
example : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |(1 / 2 : ℝ) ^ n * Real.sin (2 ^ n * x)| < 1 / 100 := by
  have h := Metric.tendstoUniformly_iff.mp
    Real.tendstoUniformly_dilated_sine_and_dense_deriv_limit.1 (1 / 100) (by norm_num)
  filter_upwards [h] with n hn x
  simpa [Real.dist_eq, abs_sub_comm] using hn x

-- The set of points where the derivatives tend to one meets every interval, here `(0, 1)`.
example : ∃ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦
    deriv (fun y : ℝ ↦ (1 / 2 : ℝ) ^ n * Real.sin (2 ^ n * y)) x) atTop (𝓝 1) := by
  obtain ⟨D, hD, hlim⟩ := Real.tendstoUniformly_dilated_sine_and_dense_deriv_limit.2
  obtain ⟨x, hxD, hx⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  exact ⟨x, hx, hlim x hxD⟩

-- Some point of `(0, 1)` has divergent differentiated partial sums.
example : ∃ x ∈ Ioo (0 : ℝ) 1, ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ deriv (fun y : ℝ ↦
    ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * Real.sin (2 ^ (n + 1) * y)) x) atTop
    (𝓝 L) := by
  obtain ⟨-, -, -, D, hD, hdiv⟩ := Real.tendstoUniformly_sum_dilated_sine_and_dense_divergence
  obtain ⟨x, hxD, hx⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  exact ⟨x, hx, hdiv x hxD⟩

-- The bumps: uniform convergence of the series, and the norms are not summable.
example : ¬ Summable (fun n : ℕ ↦ sSup ((fun x ↦
    |if 1 / ((n : ℝ) + 2) < x ∧ x < 1 / ((n : ℝ) + 1) then 1 / ((n : ℝ) + 1) else 0|) ''
      Icc 0 1)) :=
  Real.tendstoUniformlyOn_sum_bumps_and_not_summable_sup.2

-- Increasing functions: the series of `x / 2 ^ n` converges uniformly on the unit interval.
example : TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, x * (1 / 2 : ℝ) ^ n)
    (fun x ↦ ∑' n, x * (1 / 2 : ℝ) ^ n) atTop (Icc 0 1) :=
  Real.tendstoUniformlyOn_partialSums_of_monotoneOn
    (fun n x _ y _ hxy ↦ mul_le_mul_of_nonneg_right hxy (by positivity))
    (fun x _ ↦ ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left x).hasSum
      |>.tendsto_sum_nat)

-- Conditional convergence is enough: constant alternating harmonic terms, not absolutely summable.
example : ∃ l : ℝ, TendstoUniformlyOn
    (fun N (_ : ℝ) ↦ ∑ n ∈ Finset.range N, (-1) ^ n * (1 / ((n : ℝ) + 1))) (fun _ ↦ l) atTop
    (Icc 0 1) := by
  obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
    (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (fun m n hmn ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨l, Real.tendstoUniformlyOn_partialSums_of_monotoneOn (fun n _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ hl)⟩

-- The exponential series is differentiable at `x = 1`.
example : DifferentiableAt ℝ (fun x ↦ ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * x)) 1 :=
  (Real.summable_and_differentiableOn_tsum_exp_neg.2 1 (by norm_num : (0 : ℝ) < 1)
    |>.differentiableAt (Ioi_mem_nhds (by norm_num)))
