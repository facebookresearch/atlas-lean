/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.AnisotropicDiffusion
public import Mathlib.Tactic.NormNum

/-! # Tests for the anisotropic diffusion model of the helium-3 signal

The orientation density integrates to one, so the voxel signal without diffusion weighting is
the baseline signal; equal coefficients `D_L = D_T = D` give the monoexponential signal
`S₀ exp (-b D)` of a single isotropic compartment; the model under the source's hypotheses
computes its mean diffusivity and anisotropy; and the general construction also takes
coefficients and baselines outside those hypotheses.
-/

namespace DomainsTest.Biology.Physiology.AnisotropicDiffusion

open WantedExt.Biology.AnisotropicDiffusionWanted

-- Without diffusion weighting the voxel signal is the baseline signal, for any coefficients.
example (D_L D_T S₀ : ℝ) : (signalModel D_L D_T S₀).voxelSignal 0 = S₀ := by
  simp [signalModel, intervalIntegral.integral_div, integral_sin]

-- Equal coefficients `D_L = D_T = D` give the monoexponential signal `S₀ exp (-b D)`.
example (D S₀ b : ℝ) : (signalModel D D S₀).voxelSignal b = S₀ * Real.exp (-b * D) := by
  simp only [signalModel, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_sin,
    Real.cos_zero, Real.cos_pi]
  ring

-- Along the airway axis the apparent diffusion coefficient is the longitudinal one.
example (D_L D_T S₀ : ℝ) : (signalModel D_L D_T S₀).apparentDiffusion 0 = D_L := by
  simp [signalModel]

-- Under the source's hypotheses, `D_L = 3`, `D_T = 1` and `S₀ = 1` give mean diffusivity
-- `5 / 3` and anisotropy `2`.
example :
    (anisotropicDiffusionModel 3 1 1 (by norm_num) (by norm_num) (by norm_num)).meanDiffusivity =
      5 / 3 := by
  norm_num [anisotropicDiffusionModel, signalModel]

example :
    (anisotropicDiffusionModel 3 1 1 (by norm_num) (by norm_num) (by norm_num)).anisotropy = 2 := by
  norm_num [anisotropicDiffusionModel, signalModel]

-- The general construction takes a transverse coefficient above the longitudinal one and a
-- negative baseline, which the hypotheses of `anisotropicDiffusionModel` exclude.
example : (signalModel 1 2 (-1)).anisotropy = -1 := by
  norm_num [signalModel]

example : (signalModel 1 2 (-1)).voxelSignal 0 = -1 := by
  simp [signalModel, intervalIntegral.integral_div, integral_sin]

end DomainsTest.Biology.Physiology.AnisotropicDiffusion
