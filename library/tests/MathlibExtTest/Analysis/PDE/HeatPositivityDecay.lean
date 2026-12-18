/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatPositivityDecay
import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Tests for the positivity and decay of the heat evolution

* A tent-shaped initial temperature on `ℝ²`, positive only on the unit ball, gives a positive
  temperature at every point at time `1`; on the one-point space `ℝ⁰` the constant datum `1`
  stays positive.
* Smooth compactly supported data, the class of the source, are integrable, so they satisfy the
  decay bound, and on `ℝ³` their evolution tends to zero uniformly.
* On `ℝ⁰` the evolution of the constant datum `1` is `1` at every positive time, so it does not
  tend to zero: the uniform decay needs `n ≥ 1`.
-/

open MeasureTheory Filter Set
open MathlibExt.Analysis.PDE.HeatKernel
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExtTest.Analysis.PDE.HeatPositivityDecay

-- A tent of height `1` on the unit ball of `ℝ²` spreads to every point at time `1`.
example (x : E 2) : 0 < heatConvolution 2 (fun y => max 0 (1 - ‖y‖)) 1 x := by
  refine heatConvolution_pos (y₀ := 0) (by fun_prop) ⟨1, fun y => ?_⟩ (fun y => le_max_left _ _)
    (by simp) one_pos x
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [norm_nonneg y])

-- On the one-point space `ℝ⁰` the constant datum `1` stays positive.
example (t : ℝ) (ht : 0 < t) (x : E 0) : 0 < heatConvolution 0 (fun _ => 1) t x :=
  heatConvolution_pos (y₀ := 0) continuous_const ⟨1, fun _ => by simp⟩ (fun _ => zero_le_one)
    one_pos ht x

-- Smooth compactly supported data satisfy the decay bound at every point.
example {n : ℕ} {g : E n → ℝ} (hg : IsTestFunctionOn univ g) {t : ℝ} (ht : 0 < t) (x : E n) :
    |heatConvolution n g t x| ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y, |g y| :=
  abs_heatConvolution_le (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1) ht x

-- On `ℝ³`, the evolution of smooth compactly supported data tends to zero uniformly.
example {g : E 3 → ℝ} (hg : IsTestFunctionOn univ g) :
    TendstoUniformly (heatConvolution 3 g) 0 atTop :=
  (heatConvolution_supNorm_le_and_tendstoUniformly (by norm_num)
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1)).2

-- On `ℝ⁰` the evolution of the constant datum `1` does not tend to zero.
example : ¬ TendstoUniformly (heatConvolution 0 (fun _ => 1)) 0 atTop := by
  intro h
  rw [Metric.tendstoUniformly_iff] at h
  obtain ⟨t, hlt, ht⟩ := ((h (1 / 2) (by norm_num)).and (eventually_gt_atTop 0)).exists
  have h0 := hlt 0
  rw [heat_convolution_const_one 0 ht 0, Pi.zero_apply, dist_zero_left, norm_one] at h0
  norm_num at h0

end MathlibExtTest.Analysis.PDE.HeatPositivityDecay
