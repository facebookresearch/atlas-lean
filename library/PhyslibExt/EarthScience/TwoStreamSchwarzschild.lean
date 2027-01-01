/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Two-stream grey Schwarzschild equations for a planetary atmosphere

The two-stream grey Schwarzschild equations govern the upward and downward longwave radiative
flux profiles `Ip, Im : [0, τ0] → ℝ` in a plane-parallel, nonscattering atmosphere of finite
total optical depth `τ0 > 0` above a solid absorbing surface. The optical depth `τ` increases
downward (`τ = 0` at the top of the atmosphere, `τ = τ0` at the surface), scaled by a constant
diffusivity factor from vertical optical depth (`EarthScience.opticalDepth`); the blackbody
flux `B(τ) = σ T(τ)⁴` of the temperature profile `T` follows the Lambertian flux law
(`EarthScience.integrated_blackbody_flux_eq`).

## i. Overview

`IsSolution` is the system `dIp/dτ = Ip - B`, `dIm/dτ = -Im + B` on `[0, τ0]`, with one-sided
derivatives at the endpoints since the domain is a closed interval. `netFlux` is the net upward
longwave flux `F = Ip - Im`; `IsPureRadiativeEquilibrium` is its vanishing derivative, the
radiative heating condition `dF/dτ = 0`. `IsSurfaceBoundaryCondition` is the boundary-value
scenario for a planet transparent to incoming solar radiation, with absorbed solar flux `F0`
deposited at the surface and zero downward longwave flux from space.

Not stated here: the source's connection of the Eddington-approximation scaling (`D = 3/2`,
recorded in `eddingtonOpticalDepth`) to the Eddington closure `K = J/3` and the top-of-atmosphere
condition `J(0) = 2H(0)` for the angular moments of intensity, since those moments are not
defined on this page or its dependencies.

## ii. Key results

- `EarthScience.TwoStreamSchwarzschild.IsSolution`: the two-stream equations on `[0, τ0]`.
- `EarthScience.TwoStreamSchwarzschild.netFlux`: the net upward longwave flux `Ip - Im`.
- `EarthScience.TwoStreamSchwarzschild.IsPureRadiativeEquilibrium`: zero net-flux derivative.
- `EarthScience.TwoStreamSchwarzschild.IsSurfaceBoundaryCondition`: the surface boundary-value
  scenario.
- `EarthScience.TwoStreamSchwarzschild.eddingtonOpticalDepth`: the Eddington scaling `τ = 3τv/2`.

## iii. Table of contents

- A. The two-stream equations and boundary conditions

## iv. References

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010),
  Section 4.3, DOI:10.1017/CBO9780511780783.
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), Section 18.5 and Chapter 18 Appendix B, DOI:10.1017/9781107588417.
- K. N. Liou, *An Introduction to Atmospheric Radiation*, 2nd ed., Academic Press (2002),
  Section 1.4.

## A. The two-stream equations and boundary conditions
-/

@[expose] public section

namespace EarthScience.TwoStreamSchwarzschild

/-- `(Ip, Im)` solves the **two-stream grey Schwarzschild equations** on `[0, τ0]` with
temperature profile `T` and Stefan-Boltzmann constant `σ` (blackbody flux `B(τ) = σ T(τ)⁴`):
`τ` is the longwave optical depth measured downward, `τ = 0` at the top of the atmosphere and
`τ = τ0` at the surface, and `Ip`, `Im` are the upward and downward longwave fluxes. Both are
continuously differentiable on `[0, τ0]`, and for every `τ ∈ [0, τ0]`,
`dIp/dτ = Ip(τ) - σ T(τ)⁴` and `dIm/dτ = -Im(τ) + σ T(τ)⁴` as derivatives within
`[0, τ0]`. For `τ0 > 0` these are one-sided at the endpoints. For `τ0 ≤ 0` every pair
of fluxes satisfies this predicate: the interval is a singleton or empty. No sign
condition on `σ`, `T`, `τ0`, `Ip` or `Im` is assumed here.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 4.3; G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge
University Press (2017), Section 18.5. -/
structure IsSolution (σ : ℝ) (T : ℝ → ℝ) (τ0 : ℝ) (Ip Im : ℝ → ℝ) : Prop where
  /-- The upward flux is continuously differentiable on `[0, τ0]`. -/
  contDiffOn_Ip : ContDiffOn ℝ 1 Ip (Set.Icc 0 τ0)
  /-- The downward flux is continuously differentiable on `[0, τ0]`. -/
  contDiffOn_Im : ContDiffOn ℝ 1 Im (Set.Icc 0 τ0)
  /-- The upward flux satisfies `dIp/dτ = Ip - B` on `[0, τ0]`. -/
  hasDerivWithinAt_Ip :
    ∀ τ ∈ Set.Icc (0 : ℝ) τ0, HasDerivWithinAt Ip (Ip τ - σ * T τ ^ 4) (Set.Icc 0 τ0) τ
  /-- The downward flux satisfies `dIm/dτ = -Im + B` on `[0, τ0]`. -/
  hasDerivWithinAt_Im :
    ∀ τ ∈ Set.Icc (0 : ℝ) τ0, HasDerivWithinAt Im (-(Im τ) + σ * T τ ^ 4) (Set.Icc 0 τ0) τ

/-- The **net upward longwave flux** `F(τ) = Ip(τ) - Im(τ)`.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 4.3; G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge
University Press (2017), Section 18.5. -/
noncomputable def netFlux (Ip Im : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Ip τ - Im τ

/-- **Pure radiative equilibrium**: the net upward longwave flux has derivative zero
within `[0, τ0]`. For `τ0 > 0` this is the one-sided heating condition `dF/dτ = 0`
at each endpoint. For `τ0 ≤ 0` the interval is a singleton or empty, and every pair
of fluxes satisfies the predicate.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 4.3; G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge
University Press (2017), Section 18.5. -/
def IsPureRadiativeEquilibrium (τ0 : ℝ) (Ip Im : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Set.Icc (0 : ℝ) τ0, HasDerivWithinAt (netFlux Ip Im) 0 (Set.Icc 0 τ0) τ

/-- The **surface boundary condition** for a planet transparent to incoming solar radiation,
with surface temperature `Ts` (surface blackbody flux `Bs = σ Ts⁴`), absorbed solar flux `F0`
deposited at the surface, and zero downward longwave flux from space: `Im(0) = 0`,
`Ip(τ0) = Bs`, `Bs = F0 + Im(τ0)`.

Source: R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press
(2010), Section 4.3; G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge
University Press (2017), Section 18.5. -/
structure IsSurfaceBoundaryCondition (σ Ts F0 Bs : ℝ) (τ0 : ℝ) (Ip Im : ℝ → ℝ) : Prop where
  /-- The surface blackbody flux is `Bs = σ Ts⁴`. -/
  Bs_eq : Bs = σ * Ts ^ 4
  /-- No downward longwave flux arrives from space. -/
  Im_zero : Im 0 = 0
  /-- The upward flux at the surface is the surface blackbody flux. -/
  Ip_surface : Ip τ0 = Bs
  /-- The surface blackbody flux balances the absorbed solar flux and the downward flux it
  receives from the atmosphere. -/
  surface_balance : Bs = F0 + Im τ0

/-- The **Eddington-approximation scaling** of vertical optical depth `τv` by the diffusivity
factor `D = 3/2`: `τ = (3/2) τv`.

Source: G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University
Press (2017), Section 18.5 and Chapter 18 Appendix B. -/
noncomputable def eddingtonOpticalDepth (τv : ℝ) : ℝ :=
  3 / 2 * τv

end EarthScience.TwoStreamSchwarzschild
