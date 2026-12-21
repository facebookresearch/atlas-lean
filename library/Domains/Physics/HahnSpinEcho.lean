/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Hahn spin echo refocuses static dephasing

A spin of static detuning `δ` precesses as `exp (i * δ * t)` after a `π / 2` pulse at time `0`; a
`π` pulse at time `τ > 0` conjugates its transverse value, and free precession then resumes. Every
spin is back at its initial phase at time `2 * τ`, so the ensemble signal `S t = ∫ δ, m δ t ∂μ`
returns to `1` at `2 * τ` for every probability measure `μ` of detunings, and the echo around
`2 * τ` has the shape of the free-induction signal.

## Main results

* `Domains.Physics.HahnSpinEcho.spin_echo_refocusing`: the refocusing, the signal before the pulse
  and after it, the symmetry of the echo and the modulus of a relaxed echo, for every real `T₂`.
* `WantedExt.Physics.hahn_spin_echo`: the Hahn spin echo, for `T₂ > 0`, derived from the former.

## Implementation notes

The conjugate of `exp (i * δ * τ)` is `exp (-i * δ * τ)`, and precession for time `t - τ` turns it
into `exp (i * δ * (t - 2 * τ))`; integrating against `μ` gives the signal, and conjugating the
integral gives the symmetry of the echo. The relaxation factor `exp (-(2 * τ) / T₂)` is a positive
real number for every real `T₂`, so `0 < T₂` is not used: `hahn_spin_echo` keeps it as a
hypothesis of the statement it realizes.
-/

open MeasureTheory Complex

namespace Domains.Physics.HahnSpinEcho

/-- **Hahn spin echo for any relaxation time.** Let $\tau > 0$ and $T_2$ be real numbers, let $\mu$
be a probability measure on $\mathbb R$, and let $m_\delta(t) \in \mathbb C$ be given for all real
$\delta$ and $t$ with $m_\delta(t) = e^{i\delta t}$ for $0 \le t < \tau$,
$m_\delta(\tau) = \overline{e^{i\delta\tau}}$ and
$m_\delta(t) = m_\delta(\tau)\, e^{i\delta(t - \tau)}$ for $t \ge \tau$, for every $\delta$. Write
$S(t) = \int m_\delta(t)\,d\mu(\delta)$. Then $m_\delta(t) = e^{i\delta(t - 2\tau)}$ for every
$\delta$ and every $t \ge \tau$, and in particular $m_\delta(2\tau) = 1$; $S(2\tau) = 1$, and
$S(t) = \int e^{i\delta t}\,d\mu(\delta)$ for $0 \le t < \tau$;
$S(t) = \int e^{i\delta(t - 2\tau)}\,d\mu(\delta)$ for $t \ge \tau$; for $0 \le s \le \tau$,
$|S(2\tau + s)| = |S(2\tau - s)|$ and
$|S(2\tau + s)| = \left|\int e^{i\delta s}\,d\mu(\delta)\right|$; and
$\left|\int e^{-2\tau/T_2}\, m_\delta(2\tau)\,d\mu(\delta)\right| = e^{-2\tau/T_2}$, where
$-2\tau/T_2$ is read as $0$ when $T_2 = 0$.

Source: derived here. -/
public theorem spin_echo_refocusing {τ T₂ : ℝ} (hτ : 0 < τ)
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
    ‖∫ δ, (↑(Real.exp (-(2 * τ) / T₂)) : ℂ) * m δ (2 * τ) ∂μ‖ = Real.exp (-(2 * τ) / T₂) := by
  intro S
  have hecho (δ t : ℝ) (ht : τ ≤ t) : m δ t = exp (↑(δ * (t - 2 * τ)) * I) := by
    rw [hResume δ t ht, hPulse δ, ← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I]
    congr 1
    push_cast
    ring
  have hone (δ : ℝ) : m δ (2 * τ) = 1 := by
    rw [hecho δ (2 * τ) (by linarith)]
    simp
  have hafter (t : ℝ) (ht : τ ≤ t) : S t = ∫ δ, exp (↑(δ * (t - 2 * τ)) * I) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun δ => hecho δ t ht)
  refine ⟨hecho, hone, ⟨?_, fun t ht₀ ht => ?_⟩, hafter, fun s hs₀ hs => ?_, ?_⟩
  · simp [S, hone]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun δ => hFree δ t ht₀ ht)
  · have hplus : S (2 * τ + s) = ∫ δ, exp (↑(δ * s) * I) ∂μ := by
      rw [hafter _ (by linarith)]
      congr 1
      funext δ
      congr 3
      ring
    have hminus : S (2 * τ - s) = (starRingEnd ℂ) (∫ δ, exp (↑(δ * s) * I) ∂μ) := by
      rw [hafter _ (by linarith), ← integral_conj]
      congr 1
      funext δ
      rw [← exp_conj, map_mul, conj_ofReal, conj_I]
      congr 1
      push_cast
      ring
    rw [hplus, hminus, norm_conj]
    exact ⟨rfl, rfl⟩
  · simp only [hone, mul_one, integral_const, probReal_univ, one_smul]
    exact Complex.norm_of_nonneg (Real.exp_pos _).le

end Domains.Physics.HahnSpinEcho

namespace WantedExt.Physics

-- The proof does not use `0 < T₂`, which the statement keeps: it applies
-- `Domains.Physics.HahnSpinEcho.spin_echo_refocusing`.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
public theorem hahn_spin_echo {τ T₂ : ℝ} (hτ : 0 < τ) (hT₂ : 0 < T₂)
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
    ‖∫ δ, (↑(Real.exp (-(2 * τ) / T₂)) : ℂ) * m δ (2 * τ) ∂μ‖ = Real.exp (-(2 * τ) / T₂) :=
  Domains.Physics.HahnSpinEcho.spin_echo_refocusing hτ μ m hFree hPulse hResume

end WantedExt.Physics
