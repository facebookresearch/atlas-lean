/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight

/-! # Tests for the genic selection weight of a frequency path -/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight

open scoped NNReal unitInterval
open Domains.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight

/-- The constant frequency path at `1/2`. -/
private noncomputable def half : C(ℝ≥0, I) :=
  ContinuousMap.const ℝ≥0 ⟨1 / 2, by norm_num, by norm_num⟩

-- Without selection every path has weight `1`.
example (z : C(ℝ≥0, I)) (t : ℝ≥0) : genicSelectionWeight 0 z t = 1 := by
  simp [genicSelectionWeight]

-- On the constant path at `1/2` the integrand is `1/4`, so the weight up to `t` is
-- `exp (-α² t / 8)`.
example (α : ℝ) (t : ℝ≥0) :
    genicSelectionWeight α half t = Real.exp (-(α ^ 2 * t / 8)) := by
  simp only [genicSelectionWeight, half, ContinuousMap.const_apply, sub_self, mul_zero,
    zero_sub, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

-- The weight is `1` at time `0` and positive.
example (α : ℝ) (z : C(ℝ≥0, I)) : genicSelectionWeight α z 0 = 1 := by
  simp [genicSelectionWeight]

example (α : ℝ) (z : C(ℝ≥0, I)) (t : ℝ≥0) : 0 < genicSelectionWeight α z t :=
  Real.exp_pos _

end DomainsTest.Biology.PopulationGenetics.Diffusion.GenicSelectionPathWeight
