/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The Hahn spin echo refocuses static dephasing -/

open MeasureTheory Complex

namespace WantedExt.Physics

/-- Work in the frame rotating at the reference frequency, for an ensemble of spins with static
detunings `δ : ℝ` distributed according to a probability measure `μ`, with relaxation neglected.
After an ideal instantaneous `π / 2` pulse at time `0`, the transverse magnetization of the spin of
detuning `δ`, written as the complex number `m δ t`, is `exp (i * δ * t)` for `0 ≤ t < τ`, where
`τ > 0`. An ideal instantaneous `π` pulse about the in-plane axis at time `τ` maps the transverse
value just before it, `exp (i * δ * τ)`, to its complex conjugate, so that `m δ τ` is that
conjugate; after it free precession resumes: `m δ t = m δ τ * exp (i * δ * (t - τ))` for `t ≥ τ`.
The normalized signal is the ensemble average `S t = ∫ δ, m δ t ∂μ`. Then:

1. for `t ≥ τ`, `m δ t = exp (i * δ * (t - 2 * τ))` for every `δ`; in particular `m δ (2 * τ) = 1`;
2. `S (2 * τ) = 1` for every probability measure `μ`, while the free-induction signal before the
   pulse is `S t = ∫ δ, exp (i * δ * t) ∂μ` for `0 ≤ t < τ`;
3. for `t ≥ τ`, `S t = ∫ δ, exp (i * δ * (t - 2 * τ)) ∂μ`, and for `0 ≤ s ≤ τ`,
   `‖S (2 * τ + s)‖ = ‖S (2 * τ - s)‖ = ‖∫ δ, exp (i * δ * s) ∂μ‖`: the echo is symmetric about
   `2 * τ` and has the shape of the free-induction decay;
4. if each spin's transverse amplitude also decays by the factor `exp (-t / T₂)`, with `T₂ > 0`, the
   signal at `2 * τ` has modulus `exp (-(2 * τ) / T₂)`.

Static means each detuning is constant in time; diffusion through field gradients and fluctuating
fields are outside this statement.

Sources: MIT Department of Physics, *Pulsed Nuclear Magnetic Resonance: Spin Echoes* (Junior Lab
guide, 8.13–8.14), Section II.5; E. L. Hahn, *Spin echoes*, Physical Review 80 (1950), 580–594. -/
public theorem_wanted hahn_spin_echo {τ T₂ : ℝ} (hτ : 0 < τ) (hT₂ : 0 < T₂)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ → ℝ → ℂ)
    (hFree : ∀ δ t : ℝ, 0 ≤ t → t < τ → m δ t = exp (↑(δ * t) * I))
    (hPulse : ∀ δ : ℝ, m δ τ = (starRingEnd ℂ) (exp (↑(δ * τ) * I)))
    (hResume : ∀ δ t : ℝ, τ ≤ t → m δ t = m δ τ * exp (↑(δ * (t - τ)) * I)) :
    let S : ℝ → ℂ := fun t => ∫ δ, m δ t ∂μ
    (∀ δ t : ℝ, τ ≤ t → m δ t = exp (↑(δ * (t - 2 * τ)) * I)) ∧ (∀ δ : ℝ, m δ (2 * τ) = 1) ∧
    (S (2 * τ) = 1 ∧ ∀ t : ℝ, 0 ≤ t → t < τ → S t = ∫ δ, exp (↑(δ * t) * I) ∂μ) ∧
    (∀ t : ℝ, τ ≤ t → S t = ∫ δ, exp (↑(δ * (t - 2 * τ)) * I) ∂μ) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ τ →
      ‖S (2 * τ + s)‖ = ‖S (2 * τ - s)‖ ∧ ‖S (2 * τ + s)‖ = ‖∫ δ, exp (↑(δ * s) * I) ∂μ‖) ∧
    ‖∫ δ, (↑(Real.exp (-(2 * τ) / T₂)) : ℂ) * m δ (2 * τ) ∂μ‖ = Real.exp (-(2 * τ) / T₂)

end WantedExt.Physics
