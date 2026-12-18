/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.GaussianSmoothing

/-! # Tests for Gaussian smoothing -/

namespace MathlibExtTest.Analysis.PDE.GaussianSmoothing

open MeasureTheory ProbabilityTheory MathlibExt.Analysis.PDE.GaussianSmoothing
open MathlibExt.Analysis.PDE.HeatKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

-- Variance zero is the identity, not zero as for the heat-kernel convolution at time zero.
example (f : V → ℝ) (x : V) : heat 0 f x = f x := heat_zero f x

-- Smoothing preserves constants.
example (c s : ℝ) (x : V) : heat s (fun _ => c) x = c := by
  simp [heat]

-- Variances add: two unit smoothings make one smoothing of variance two.
example {f : V → ℝ} {C : ℝ} (hf : Continuous f) (hC : ∀ z, ‖f z‖ ≤ C) (x : V) :
    heat 1 (heat 1 f) x = heat 2 f x := by
  have h := heat_heat hf hC zero_le_one zero_le_one x
  norm_num at h
  exact h

-- The heat kernel at time `t` has covariance `2t`, so time `1/2` is variance `1`.
example {f : V → ℝ} (hf : Continuous f) (x : V) :
    ∫ z, heatKernel V (1 / 2) z * f (x - z) = heat 1 f x := by
  have h := integral_heatKernel_mul_sub (V := V) (t := 1 / 2) (by norm_num) hf x
  norm_num at h
  exact h

-- The Laplacian of a constant vanishes, computed in any orthonormal basis.
example {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (c : ℝ) (z : V) :
    Laplacian.laplacian (fun _ : V => c) z = 0 := by
  rw [laplacian_eq_sum_fderiv b contDiff_const z]
  simp

-- The first Taylor bound applies to constants, with remainder zero.
example (c s : ℝ) (hs : 0 ≤ s) (x : V) : |heat s (fun _ => c) x - c| ≤ 0 / 2 * s :=
  (BddSmooth.const c).abs_heat_sub_le (fun z => by
    rw [laplacian_eq_sum_fderiv (stdOrthonormalBasis ℝ V) contDiff_const z]; simp) hs x

end MathlibExtTest.Analysis.PDE.GaussianSmoothing
