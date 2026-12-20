/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace WantedExt.Biology.AnisotropicDiffusionWanted

/-- Signal quantities for identical cylindrical acinar airways with shared effective
longitudinal and transverse diffusion coefficients `D_L` and `D_T` and baseline signal `S₀`.
Angles are measured in radians from an airway's axis to the diffusion-sensitizing gradient.
For `α ∈ [0, π]`, the apparent diffusion coefficient is
`apparentDiffusion α = D_L * cos(α)^2 + D_T * sin(α)^2` and the orientation density is
`orientationDensity α = sin(α) / 2`; for `b ≥ 0` and `α ∈ [0, π]`, the single-airway signal is
`airwaySignal b α = S₀ * exp(-b * apparentDiffusion α)`; for `b ≥ 0`, the voxel signal is
`voxelSignal b = ∫ α in 0..π, orientationDensity α * airwaySignal b α`, which equals
`S₀ * ∫ α in 0..π, (sin(α) / 2) * exp(-b * (D_L * cos(α)^2 + D_T * sin(α)^2))`.
The mean diffusivity is `meanDiffusivity = D_L / 3 + 2 * D_T / 3` and the anisotropy is
`anisotropy = D_L - D_T`. The structure imposes no sign conditions on `D_L`, `D_T` or `S₀`. -/
structure SignalModel (D_L D_T S₀ : ℝ) where
  apparentDiffusion : ℝ → ℝ
  apparentDiffusion_eq : ∀ α ∈ Set.Icc 0 Real.pi,
    apparentDiffusion α = D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2
  airwaySignal : ℝ → ℝ → ℝ
  airwaySignal_eq : ∀ b : ℝ, 0 ≤ b → ∀ α ∈ Set.Icc 0 Real.pi,
    airwaySignal b α = S₀ * Real.exp (-b * apparentDiffusion α)
  orientationDensity : ℝ → ℝ
  orientationDensity_eq : ∀ α ∈ Set.Icc 0 Real.pi,
    orientationDensity α = Real.sin α / 2
  voxelSignal : ℝ → ℝ
  voxelSignal_average : ∀ b : ℝ, 0 ≤ b →
    voxelSignal b = ∫ α in (0 : ℝ)..Real.pi, orientationDensity α * airwaySignal b α
  voxelSignal_eq : ∀ b : ℝ, 0 ≤ b →
    voxelSignal b = S₀ * ∫ α in (0 : ℝ)..Real.pi,
      (Real.sin α / 2) * Real.exp (-b * (D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2))
  meanDiffusivity : ℝ
  meanDiffusivity_eq : meanDiffusivity = D_L / 3 + 2 * D_T / 3
  anisotropy : ℝ
  anisotropy_eq : anisotropy = D_L - D_T

/-- The anisotropic diffusion model of the helium-3 signal in acinar airways. Each airway
is treated as a cylinder, with apparent longitudinal diffusion coefficient `D_L` along its
axis and transverse coefficient `D_T` across it, satisfying `D_L > D_T > 0`. The baseline
signal is `S₀ > 0`. The apparent diffusion coefficient at angle `α ∈ [0, π]` to the gradient
is `D_L * cos(α)^2 + D_T * sin(α)^2`, and the single-airway signal at diffusion weighting
`b ≥ 0` is `S₀ * exp(-b * ADC(α))`.

All airways in a voxel share these effective coefficients and are uniformly oriented on
the sphere: their polar angle has density `sin(α) / 2` on `[0, π]`. Averaging the airway
signal against this density gives, for `b ≥ 0`, the voxel signal
`S₀ * ∫ α in 0..π, (sin(α) / 2) * exp(-b * (D_L * cos(α)^2 + D_T * sin(α)^2))`.
The mean diffusivity is `D_L / 3 + 2 * D_T / 3`, and the anisotropy is `D_L - D_T`.

The effective voxel values `D_L` and `D_T` are estimated by fitting this family of voxel
signals to measurements at multiple nonnegative diffusion weightings: for
`b : Fin n → ℝ`, the predicted signal vector is `fun i => model.voxelSignal (b i)`.
This fitting interpretation specifies the forward model without choosing an estimator.
Cylinder geometry enters through the axial and transverse coefficients; no cylinder
radius or length is required by these signal equations.

Source: D. A. Yablonskiy et al., "Quantitative in vivo assessment of lung microstructure
at the alveolar level with hyperpolarized ³He diffusion MRI", Proceedings of the National
Academy of Sciences 99(5) (2002), 3111–3116, Theory, Equation 4, Equation 5 (first line),
Equation 6, and the assumption of similar airways with effective voxel coefficients,
https://doi.org/10.1073/pnas.052594699. -/
public def_wanted anisotropicDiffusionModel (D_L D_T S₀ : ℝ)
    (hLT : D_T < D_L) (hT : 0 < D_T) (hS₀ : 0 < S₀) : SignalModel D_L D_T S₀

end WantedExt.Biology.AnisotropicDiffusionWanted
