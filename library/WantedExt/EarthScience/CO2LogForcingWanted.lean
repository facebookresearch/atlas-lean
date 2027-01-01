/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PhyslibExt.EarthScience.OpticalDepth
import PhyslibExt.EarthScience.RemoteSensing

/-!
# Logarithmic CO₂ radiative forcing from exponential band wings

When the band-centre optical depth exceeds 1 at both concentrations, the unit-optical-depth
band edges shift logarithmically with concentration, so the step-model outgoing-flux reduction
scales as `log (C / C₀)`.
-/

@[expose] public section

namespace EarthScience

/-- Two-level step-model outgoing spectral flux: `Ftrop` (cold tropopause emission)
inside the band `|ν - ν0| ≤ Δ` and `Fs` (warm surface emission) outside it. -/
noncomputable def co2StepFlux (Ftrop Fs ν0 Δ ν : ℝ) : ℝ :=
  if |ν - ν0| ≤ Δ then Ftrop else Fs

/-- Logarithmic CO₂ radiative forcing from exponential absorption band wings:
let the width `νw`, the opacity `κ₀`, the column mass `M` and the concentrations `C`, `C₀` be
positive, with both centre depths `C * M * κ₀` and `C₀ * M * κ₀` greater than 1. For
`κ ν = κ₀ * exp (-|ν - ν₀| / νw)` and column depth `C * M * κ ν`, the positive
unit-depth half-width satisfies `Δν C = νw * log (C * M * κ₀)`, each wing shifts outward by the
signed amount `νw * log (C / C₀)`, and the forcing, defined as the integral over all wavenumbers
of the baseline-minus-current step-flux difference
(`∫ ν, (co2StepFlux C₀ ν - co2StepFlux C ν)`), equals
`2 * νw * ΔFB * log (C / C₀)`, hence `2 * νw * ΔFB * log 2` when `C = 2 * C₀`.
Here `Fs - Ftrop = ΔFB` is the constant spectral flux contrast across the shifted
wings, with `Fs` the surface and `Ftrop` the tropopause spectral flux level.
The column depth is the `EarthScience.opticalDepth` concept and the step model
approximates the `EarthScience.RadiativeTransfer.explicit_form` solution.
Sources: D. J. Wilson and J. Gea-Banacloche, Am. J. Phys. 80(4) (2012) §III,
DOI:10.1119/1.3681188; D. M. Romps, J. T. Seeley and J. P. Edman, J. Climate
35(13) (2022) §2, DOI:10.1175/JCLI-D-21-0275.1; R. T. Pierrehumbert, Principles
of Planetary Climate (2010) §4.4, DOI:10.1017/CBO9780511780783. -/
theorem_wanted co2_log_forcing
    (ν0 νw κ0 M C0 C ΔFB Ftrop Fs : ℝ) (κ Δν : ℝ → ℝ)
    (hν0 : 0 < ν0) (hνw : 0 < νw) (hκ0 : 0 < κ0) (hM : 0 < M)
    (hC0 : 0 < C0) (hC : 0 < C)
    (hκ : ∀ ν, κ ν = κ0 * Real.exp (-|ν - ν0| / νw))
    (hthick0 : 1 < C0 * M * κ0) (hthick : 1 < C * M * κ0)
    (hpos0 : 0 < Δν C0) (hpos : 0 < Δν C)
    (hdef0 : C0 * M * κ (ν0 + Δν C0) = 1 ∧ C0 * M * κ (ν0 - Δν C0) = 1)
    (hdef : C * M * κ (ν0 + Δν C) = 1 ∧ C * M * κ (ν0 - Δν C) = 1)
    (hΔFB : 0 < ΔFB)
    (hflux : ΔFB = Fs - Ftrop) :
    Δν C = νw * Real.log (C * M * κ0)
      ∧ Δν C0 = νw * Real.log (C0 * M * κ0)
      ∧ Δν C - Δν C0 = νw * Real.log (C / C0)
      ∧ (∫ ν, (co2StepFlux Ftrop Fs ν0 (Δν C0) ν
          - co2StepFlux Ftrop Fs ν0 (Δν C) ν) ∂MeasureTheory.volume)
          = 2 * νw * ΔFB * Real.log (C / C0)
      ∧ (C = 2 * C0 → (∫ ν, (co2StepFlux Ftrop Fs ν0 (Δν C0) ν
          - co2StepFlux Ftrop Fs ν0 (Δν C) ν) ∂MeasureTheory.volume)
          = 2 * νw * ΔFB * Real.log 2)

end EarthScience
