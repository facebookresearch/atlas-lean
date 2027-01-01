/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Anisotropic diffusion model of the helium-3 signal in acinar airways

Each acinar airway is a cylinder in which helium-3 diffuses with an apparent longitudinal
coefficient `D_L` along its axis and an apparent transverse coefficient `D_T` across it. An
airway whose axis makes angle `α` with the diffusion-sensitizing gradient has apparent diffusion
coefficient `D_L cos² α + D_T sin² α` and signal `S₀ exp (-b ADC(α))` at diffusion weighting `b`.
Averaging over orientations uniform on the sphere, with density `sin α / 2` on `[0, π]`, gives
the voxel signal.

## Main definitions

* `SignalModel D_L D_T S₀`: the model's signal quantities, each pinned by its formula.
* `signalModel`: these quantities for any real `D_L`, `D_T` and `S₀`.
* `anisotropicDiffusionModel`: the model under the hypotheses `D_L > D_T > 0` and `S₀ > 0`; it
  is `signalModel`, which needs none of them.

## Implementation notes

The structure and `anisotropicDiffusionModel` keep the full names, binders and docstrings under
which they were stated as wanted definitions, so their pages stay linked.

## References

* [D. A. Yablonskiy et al., *Quantitative in vivo assessment of lung microstructure at the
  alveolar level with hyperpolarized ³He diffusion MRI* (Theoretical Background, Equations
  3–6)][yablonskiy2002quantitative]
-/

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
  /-- The apparent diffusion coefficient `apparentDiffusion α` of an airway at angle `α`. -/
  apparentDiffusion : ℝ → ℝ
  apparentDiffusion_eq : ∀ α ∈ Set.Icc 0 Real.pi,
    apparentDiffusion α = D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2
  /-- The single-airway signal `airwaySignal b α` at diffusion weighting `b` and angle `α`. -/
  airwaySignal : ℝ → ℝ → ℝ
  airwaySignal_eq : ∀ b : ℝ, 0 ≤ b → ∀ α ∈ Set.Icc 0 Real.pi,
    airwaySignal b α = S₀ * Real.exp (-b * apparentDiffusion α)
  /-- The orientation density `orientationDensity α` at angle `α`. -/
  orientationDensity : ℝ → ℝ
  orientationDensity_eq : ∀ α ∈ Set.Icc 0 Real.pi,
    orientationDensity α = Real.sin α / 2
  /-- The voxel signal `voxelSignal b` at diffusion weighting `b`. -/
  voxelSignal : ℝ → ℝ
  voxelSignal_average : ∀ b : ℝ, 0 ≤ b →
    voxelSignal b = ∫ α in (0 : ℝ)..Real.pi, orientationDensity α * airwaySignal b α
  voxelSignal_eq : ∀ b : ℝ, 0 ≤ b →
    voxelSignal b = S₀ * ∫ α in (0 : ℝ)..Real.pi,
      (Real.sin α / 2) * Real.exp (-b * (D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2))
  /-- The mean diffusivity. -/
  meanDiffusivity : ℝ
  meanDiffusivity_eq : meanDiffusivity = D_L / 3 + 2 * D_T / 3
  /-- The anisotropy. -/
  anisotropy : ℝ
  anisotropy_eq : anisotropy = D_L - D_T

/-- **Signal quantities of the anisotropic airway model for any coefficients.** For real
numbers $D_L$, $D_T$ and $S_0$, these are the signal quantities (`SignalModel`) of identical
cylindrical airways with longitudinal and transverse diffusion coefficients $D_L$ and $D_T$ and
baseline signal $S_0$, each given by its formula at every real angle $\alpha$ and every real
diffusion weighting $b$: the apparent diffusion coefficient
$\mathrm{ADC}(\alpha) = D_L \cos^2\alpha + D_T \sin^2\alpha$, the orientation density
$\sin\alpha / 2$, which is a probability density of the angle on $[0, \pi]$ but can be negative
outside it (it is $-1/2$ at $\alpha = -\pi/2$), the single-airway signal
$S_0 \exp(-b\, \mathrm{ADC}(\alpha))$, the voxel signal

$$S(b) = S_0 \int_0^\pi \frac{\sin\alpha}{2}
  \exp\bigl(-b\,(D_L \cos^2\alpha + D_T \sin^2\alpha)\bigr)\, d\alpha,$$

the mean diffusivity $D_L / 3 + 2 D_T / 3$ and the anisotropy $D_L - D_T$. No sign conditions
are imposed on $D_L$, $D_T$ or $S_0$.

Source: introduced here, for the signal model of [D. A. Yablonskiy et al., *Quantitative in
vivo assessment of lung microstructure at the alveolar level with hyperpolarized ³He diffusion
MRI* (Theoretical Background, Equations 3–6)][yablonskiy2002quantitative], which gives these
formulas for airways modelled as long cylinders sharing one pair of longitudinal and
transverse apparent diffusion coefficients, with the uniform orientation density
$\sin\alpha/2$ on $[0, \pi]$, $S_0$ the signal without diffusion weighting, and the
assumption $D_L > D_T$ in its discussion of Equation 7. -/
noncomputable def signalModel (D_L D_T S₀ : ℝ) : SignalModel D_L D_T S₀ where
  apparentDiffusion α := D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2
  apparentDiffusion_eq _ _ := rfl
  airwaySignal b α := S₀ * Real.exp (-b * (D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2))
  airwaySignal_eq _ _ _ _ := rfl
  orientationDensity α := Real.sin α / 2
  orientationDensity_eq _ _ := rfl
  voxelSignal b := S₀ * ∫ α in (0 : ℝ)..Real.pi,
    (Real.sin α / 2) * Real.exp (-b * (D_L * Real.cos α ^ 2 + D_T * Real.sin α ^ 2))
  voxelSignal_average b _ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext α
    ring
  voxelSignal_eq _ _ := rfl
  meanDiffusivity := D_L / 3 + 2 * D_T / 3
  meanDiffusivity_eq := rfl
  anisotropy := D_L - D_T
  anisotropy_eq := rfl

-- `anisotropicDiffusionModel` is `signalModel`, which needs none of the three hypotheses.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
noncomputable def anisotropicDiffusionModel (D_L D_T S₀ : ℝ)
    (hLT : D_T < D_L) (hT : 0 < D_T) (hS₀ : 0 < S₀) : SignalModel D_L D_T S₀ :=
  signalModel D_L D_T S₀

end WantedExt.Biology.AnisotropicDiffusionWanted
