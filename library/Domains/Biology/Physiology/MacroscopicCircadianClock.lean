/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Single-population macroscopic model of the human circadian clock

The state has a light-processing variable, a collective amplitude and a mean phase.
The equations specify a reduced model; they do not assert an exact microscopic closure.
-/

@[expose] public section

namespace Domains.Biology.Physiology.MacroscopicCircadianClock

/-- Parameters of the single-population macroscopic circadian model of Hannay, Booth and Forger.
`α₀`, `δ`, `G`, `I₀` and `p` are positive light-processing constants, `D` is the nonnegative noise
strength, and `γ` is the positive width of the distribution of natural frequencies. `K` and `β`
are the coupling strength and phase lag, `ω₀` is the median angular frequency, and `σ`, `A₁`,
`A₂`, `βL₁` and `βL₂` are light-response constants; these last eight parameters have no sign
restrictions. Time is in hours and phase is in radians. -/
structure Params where
  α₀ : ℝ
  δ : ℝ
  G : ℝ
  I₀ : ℝ
  p : ℝ
  D : ℝ
  γ : ℝ
  K : ℝ
  β : ℝ
  ω₀ : ℝ
  σ : ℝ
  A₁ : ℝ
  A₂ : ℝ
  βL₁ : ℝ
  βL₂ : ℝ
  alpha0_pos : 0 < α₀
  delta_pos : 0 < δ
  gain_pos : 0 < G
  intensity_pos : 0 < I₀
  exponent_pos : 0 < p
  noise_nonneg : 0 ≤ D
  width_pos : 0 < γ

/-- Light activation rate `α₀ L^p / (L^p + I₀)` for a raw light level `L`. The model uses this at
`L ≥ 0`, where the denominator is positive, including in darkness (`L = 0`).

Source: K. M. Hannay, V. Booth and D. B. Forger, *Macroscopic Models for Human Circadian Rhythms*,
J. Biological Rhythms 34 (2019), 658–671, p. 661, Eq. (5b), a modification of the
Kronauer–Jewett Process L formalism. -/
noncomputable def lightActivation (a : Params) (L : ℝ) : ℝ :=
  a.α₀ * L ^ a.p / (L ^ a.p + a.I₀)

/-- Processed light `B = G (1 - n) α(L)` for raw light level `L` and light-processing state `n`.
Source: Hannay, Booth and Forger (2019), p. 661, Eq. (5c). -/
noncomputable def processedLight (a : Params) (L n : ℝ) : ℝ :=
  a.G * (1 - n) * lightActivation a L

/-- The first complex order parameter `Z₁ = R exp(i ψ)` of a macroscopic state with collective
amplitude `R` and mean phase `ψ`. Source: Hannay, Booth and Forger (2019), p. 663, Fig. 1. -/
noncomputable def firstOrderParameter (R ψ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))

/-- **Macroscopic model of the human circadian clock.** For the parameters `a : Params`, the
raw light function `L` is pointwise nonnegative and time is in hours. A trajectory consists of
`n` (light-processing state), `R` (collective amplitude), and `ψ` (mean phase in radians), on
a nonempty real interval `J`, with `0 < R(t) ≤ 1`. The order parameter is `R exp(i ψ)`; it is
computed by `firstOrderParameter` and is not an independent dynamical variable. There is no
additional range condition on `n` or sign condition on `ψ`.

Write `α = lightActivation a (L t)` and `B = processedLight a (L t) (n t)` at time `t`. Then
`n' = 60 (α (1 - n) - δ n)`, `R' = -(D + γ) R + (K/2) cos(β) R (1 - R^4) + L_R`, and
`ψ' = ω₀ + (K/2) sin(β) (1 + R^4) + L_ψ`, where
`L_R = (A₁/2) B (1 - R^4) cos(ψ + βL₁) + (A₂/2) B R (1 - R^8) cos(2 ψ + βL₂)` and
`L_ψ = σ B - (A₁/2) B (1/R + R^3) sin(ψ + βL₁) - (A₂/2) B (1 + R^8) sin(2 ψ + βL₂)`.
Use these right-hand sides in integral form: for every two endpoints in `J`, each is interval
integrable and its oriented integral equals the corresponding change in `n`, `R` or `ψ`.
This permits light schedules with jumps without requiring a derivative at the switch.
The page's maximal-interval convention means maximal under extension: a solution on a larger
interval with the same parameters and light and agreeing on `J` must have the same interval.
Neither existence nor continuation through `R = 0` is asserted.

Source: K. M. Hannay, V. Booth and D. B. Forger, *Macroscopic Models for Human Circadian Rhythms*,
J. Biological Rhythms 34 (2019), 658–671, https://doi.org/10.1177/0748730419878298, p. 661,
Eq. (5a–c) for Process L and p. 663, Fig. 1 for the amplitude and phase equations. The nonnegativity
of `D`, strict lower bound on `R` and maximal-interval convention are the page's modeling choices.
The integral formulation is used here to accommodate discontinuous light. -/
def IsMacroscopicClock (a : Params) (L : ℝ → ℝ) (J : Set ℝ) (n R ψ : ℝ → ℝ) : Prop :=
  let solvesOn := fun (I : Set ℝ) (n R ψ : ℝ → ℝ) =>
    let nRate := fun t => 60 * (lightActivation a (L t) * (1 - n t) - a.δ * n t)
    let rRate := fun t =>
      let r := R t
      let phase := ψ t
      let B := processedLight a (L t) (n t)
      let ampLight := a.A₁ / 2 * B * (1 - r ^ 4) * Real.cos (phase + a.βL₁) +
        a.A₂ / 2 * B * r * (1 - r ^ 8) * Real.cos (2 * phase + a.βL₂)
      show ℝ from -(a.D + a.γ) * r + a.K / 2 * Real.cos a.β * r * (1 - r ^ 4) + ampLight
    let phaseRate := fun t =>
      let r := R t
      let phase := ψ t
      let B := processedLight a (L t) (n t)
      let phaseLight := a.σ * B - a.A₁ / 2 * B * (1 / r + r ^ 3) * Real.sin (phase + a.βL₁) -
        a.A₂ / 2 * B * (1 + r ^ 8) * Real.sin (2 * phase + a.βL₂)
      a.ω₀ + a.K / 2 * Real.sin a.β * (1 + r ^ 4) + phaseLight
    I.Nonempty ∧ I.OrdConnected ∧ (∀ t ∈ I, R t ∈ Set.Ioc 0 1) ∧
      ∀ s ∈ I, ∀ t ∈ I,
        IntervalIntegrable nRate MeasureTheory.volume s t ∧
        IntervalIntegrable rRate MeasureTheory.volume s t ∧
        IntervalIntegrable phaseRate MeasureTheory.volume s t ∧
        n t - n s = (∫ u in s..t, nRate u) ∧
        R t - R s = (∫ u in s..t, rRate u) ∧
        ψ t - ψ s = (∫ u in s..t, phaseRate u)
  (∀ t, 0 ≤ L t) ∧ solvesOn J n R ψ ∧
    ∀ (I : Set ℝ) (n' R' ψ' : ℝ → ℝ), J ⊆ I →
      Set.EqOn n' n J → Set.EqOn R' R J → Set.EqOn ψ' ψ J →
      solvesOn I n' R' ψ' → I = J

end Domains.Biology.Physiology.MacroscopicCircadianClock
