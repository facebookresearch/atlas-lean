/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.MacroscopicCircadianClock

/-!
# Two-population macroscopic model of the human circadian clock

The ventral and dorsal populations each have an amplitude and a phase. Only the ventral
population receives the processed light signal.
-/

@[expose] public section

namespace Domains.Biology.Physiology.TwoPopulationCircadianClock

/-- The two populations have a common positive dispersion `γ`, real median frequencies `ωv`,
`ωd` and four real couplings, with the source index first (`Kdv` acts on the ventral clock).
The light processor has positive constants `α₀`, `δ`, `G`, `I₀`, `p`; the five light-response
constants `σ`, `A₁`, `A₂`, `βL₁`, `βL₂` are arbitrary reals.

Source: K. M. Hannay, V. Booth and D. B. Forger, *Macroscopic Models for Human Circadian Rhythms*,
Journal of Biological Rhythms 34(6) (2019), 658–671, Eq. (5) and Fig. 2. -/
structure Params where
  α₀ : ℝ
  δ : ℝ
  G : ℝ
  I₀ : ℝ
  p : ℝ
  γ : ℝ
  ωv : ℝ
  ωd : ℝ
  Kvv : ℝ
  Kdd : ℝ
  Kvd : ℝ
  Kdv : ℝ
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
  width_pos : 0 < γ

namespace Internal

noncomputable def ventralRate (a : Params) (v d ψv ψd B : ℝ) : ℝ :=
  -a.γ * v + a.Kvv / 2 * v * (1 - v ^ 4) +
    a.Kdv / 2 * d * (1 - v ^ 4) * Real.cos (ψd - ψv) +
    (a.A₁ / 2 * B * (1 - v ^ 4) * Real.cos (ψv + a.βL₁) +
      a.A₂ / 2 * B * v * (1 - v ^ 8) * Real.cos (2 * ψv + a.βL₂))

noncomputable def dorsalRate (a : Params) (v d ψv ψd : ℝ) : ℝ :=
  -a.γ * d + a.Kdd / 2 * d * (1 - d ^ 4) +
    a.Kvd / 2 * v * (1 - d ^ 4) * Real.cos (ψd - ψv)

end Internal

/-- **Two-population macroscopic circadian clock.** Under nonnegative light `L`, the five real
coordinates are the light-processing state `n`, amplitudes `Rv`, `Rd` in `(0,1]` and phases
`ψv`, `ψd` in radians. Time is in hours. With `α = α₀ L^p / (L^p + I₀)` and `B = G (1-n) α`,
the light processor has rate `60 (α (1-n) - δ n)`. Each amplitude `R` has damping `-γ R` and
coupling `(1-R^4)/2` times the sum of its own weighted amplitude and the incoming weighted
amplitude times `cos(ψd-ψv)`. The phase rate adds to its median frequency the incoming weighted
amplitude times `(1/R + R^3)/2` times the sine of the incoming phase minus its own phase.
Only the ventral rates receive the light terms: writing `R = Rv`, `ψ = ψv`, these are
`B (A₁ (1-R^4) cos(ψ+βL₁) + A₂ R (1-R^8) cos(2ψ+βL₂))/2` for amplitude and
`σ B - B (A₁ (1/R+R^3) sin(ψ+βL₁) + A₂ (1+R^8) sin(2ψ+βL₂))/2` for phase.

On the nonempty interval `J` each rate is integrable between any two times and its oriented
integral is the change in its coordinate. We require maximality under extensions agreeing on
all five coordinates, with unchanged parameters and light. No continuation through zero
amplitude is required.

Source: K. M. Hannay, V. Booth and D. B. Forger, *Macroscopic Models for Human Circadian Rhythms*,
Journal of Biological Rhythms 34(6) (2019), 658–671, Results, *Two-population model*, Fig. 2
and Eq. (5) for light processing. The integral and maximal-interval conventions are taken here. -/
def IsTwoPopulationClock (a : Params) (L : ℝ → ℝ) (J : Set ℝ)
    (n Rv Rd ψv ψd : ℝ → ℝ) : Prop :=
  -- The light processor does not use the single population's noise, coupling, lag or frequency.
  let light : MacroscopicCircadianClock.Params :=
    ⟨a.α₀, a.δ, a.G, a.I₀, a.p, 0, a.γ, 0, 0, 0, a.σ, a.A₁, a.A₂, a.βL₁, a.βL₂,
      a.alpha0_pos, a.delta_pos, a.gain_pos, a.intensity_pos, a.exponent_pos, le_rfl, a.width_pos⟩
  let solvesOn := fun (I : Set ℝ) (n Rv Rd ψv ψd : ℝ → ℝ) =>
    let B := fun t => MacroscopicCircadianClock.processedLight light (L t) (n t)
    let dn := fun t =>
      60 * (MacroscopicCircadianClock.lightActivation light (L t) * (1 - n t) - a.δ * n t)
    let dv := fun t => Internal.ventralRate a (Rv t) (Rd t) (ψv t) (ψd t) (B t)
    let dd := fun t => Internal.dorsalRate a (Rv t) (Rd t) (ψv t) (ψd t)
    let dψv := fun t =>
      let phaseLight := a.σ * B t -
        a.A₁ / 2 * B t * (1 / Rv t + Rv t ^ 3) * Real.sin (ψv t + a.βL₁) -
        a.A₂ / 2 * B t * (1 + Rv t ^ 8) * Real.sin (2 * ψv t + a.βL₂)
      a.ωv + a.Kdv / 2 * Rd t * (1 / Rv t + Rv t ^ 3) * Real.sin (ψd t - ψv t) + phaseLight
    let dψd := fun t =>
      a.ωd - a.Kvd / 2 * Rv t * (1 / Rd t + Rd t ^ 3) * Real.sin (ψd t - ψv t)
    let evolves := fun (x rate : ℝ → ℝ) => ∀ s ∈ I, ∀ t ∈ I,
      IntervalIntegrable rate MeasureTheory.volume s t ∧ x t - x s = (∫ u in s..t, rate u)
    I.Nonempty ∧ I.OrdConnected ∧ (∀ t ∈ I, Rv t ∈ Set.Ioc 0 1 ∧ Rd t ∈ Set.Ioc 0 1) ∧
      evolves n dn ∧ evolves Rv dv ∧ evolves Rd dd ∧ evolves ψv dψv ∧ evolves ψd dψd
  (∀ t, 0 ≤ L t) ∧ solvesOn J n Rv Rd ψv ψd ∧
    ∀ (I : Set ℝ) (n' Rv' Rd' ψv' ψd' : ℝ → ℝ), J ⊆ I →
      Set.EqOn n' n J → Set.EqOn Rv' Rv J → Set.EqOn Rd' Rd J →
      Set.EqOn ψv' ψv J → Set.EqOn ψd' ψd J → solvesOn I n' Rv' Rd' ψv' ψd' → I = J

end Domains.Biology.Physiology.TwoPopulationCircadianClock
