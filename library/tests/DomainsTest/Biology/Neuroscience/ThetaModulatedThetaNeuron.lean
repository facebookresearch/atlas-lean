/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ThetaModulatedThetaNeuron
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Tests of the theta-modulated theta neuron: the unmodulated cell

With no coupling ($\lambda = 0$) the input is the constant drive $I_E$. The tests check that:
for $I_E = 1$ the function $\theta(t) = 2t - \pi$ is a phase starting at the reset that spikes
exactly at the integer multiples of $\pi$; for every $I_E > 0$, every phase starting at the reset
spikes exactly at the times $k\pi/\sqrt{I_E}$ with $k$ an integer; and, for $\varepsilon\omega > 0$,
the least positive spike time of such a phase is $\pi/\sqrt{I_E}$.
-/

open Real Domains.Biology.Neuroscience.ThetaModulatedThetaNeuron

namespace DomainsTest.Biology.Neuroscience.ThetaModulatedThetaNeuron

/-- With $\lambda = 0$ and $I_E = 1$, for all real $\varepsilon$ and $\omega$, the function
$\theta(t) = 2t - \pi$ is a phase of the theta neuron with the input `drive 1 0 ε ω`, it starts
at the reset $\theta(0) = -\pi$, and it spikes at a time $t$ if and only if $t$ is an integer
multiple of $\pi$. -/
example (ε ω : ℝ) :
    IsPhase (drive 1 0 ε ω) (fun t ↦ 2 * t - π) ∧ (fun t : ℝ ↦ 2 * t - π) 0 = -π ∧
      ∀ t, IsSpike (fun t ↦ 2 * t - π) t ↔ ∃ k : ℤ, t = k * π := by
  refine ⟨isPhase_iff.mpr fun t ↦ ?_, by ring, fun t ↦ ?_⟩
  · refine (((hasDerivAt_id' t).const_mul 2).sub_const π).congr_deriv ?_
    rw [drive_def]
    ring
  · rw [isSpike_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by push_cast; rw [hk]; ring⟩

/-- With $\lambda = 0$ and a constant drive $I_E > 0$, for all real $\varepsilon$ and $\omega$,
every phase $\theta$ of the theta neuron with the input `drive I_E 0 ε ω` that starts at the
reset $\theta(0) = -\pi$ spikes at a time $t$ if and only if $t = k\pi/\sqrt{I_E}$ for an
integer $k$. -/
example (I_E ε ω : ℝ) (hI : 0 < I_E) {θ : ℝ → ℝ} (hθ : IsPhase (drive I_E 0 ε ω) θ)
    (hθ0 : θ 0 = -π) (t : ℝ) : IsSpike θ t ↔ ∃ k : ℤ, t = k * π / √I_E := by
  have hs : 0 < √I_E := Real.sqrt_pos.mpr hI
  have hd : ∀ s, HasDerivAt (fun s ↦ sin (√I_E * s)) (cos (√I_E * s) * √I_E) s := fun s ↦
    (((hasDerivAt_id' s).const_mul √I_E).sin).congr_deriv (by ring)
  have hderiv : deriv (fun s ↦ sin (√I_E * s)) = fun s ↦ cos (√I_E * s) * √I_E :=
    funext fun s ↦ (hd s).deriv
  have hu : SolvesLinear (drive I_E 0 ε ω) (fun s ↦ sin (√I_E * s)) := by
    refine solvesLinear_iff.mpr fun s ↦ ⟨by rw [hderiv]; exact hd s, ?_⟩
    rw [hderiv]
    refine ((((hasDerivAt_id' s).const_mul √I_E).cos).mul_const √I_E).congr_deriv ?_
    rw [drive_def]
    linear_combination (-sin (√I_E * s)) * Real.mul_self_sqrt hI.le
  have h := (isSpike_iff_eq_zero hθ hθ0 hu (by simp) (by rw [hderiv]; simp [hs.ne']) t).1
  rw [h, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by field_simp; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; field_simp⟩

/-- With $\lambda = 0$, a constant drive $I_E > 0$ and $\varepsilon\omega > 0$, every phase
$\theta$ of the theta neuron with the input `drive I_E 0 ε ω` that starts at the reset
$\theta(0) = -\pi$ has least positive spike time $\pi/\sqrt{I_E}$. -/
example (I_E ε ω : ℝ) (hI : 0 < I_E) (hεω : 0 < ε * ω) {θ : ℝ → ℝ}
    (hθ : IsPhase (drive I_E 0 ε ω) θ) (hθ0 : θ 0 = -π) :
    IsLeast {t | 0 < t ∧ IsSpike θ t} (π / √I_E) := by
  have hs : 0 < √I_E := Real.sqrt_pos.mpr hI
  set c := 2 * √I_E / (ε * ω) with hc
  have hcpos : 0 < c := by positivity
  have hd : ∀ z, HasDerivAt (fun z ↦ sin (c * z)) (cos (c * z) * c) z := fun z ↦
    (((hasDerivAt_id' z).const_mul c).sin).congr_deriv (by ring)
  have hderiv : deriv (fun z ↦ sin (c * z)) = fun z ↦ cos (c * z) * c :=
    funext fun z ↦ (hd z).deriv
  have hcc : c * c = 4 * I_E / (ε * ω) ^ 2 := by
    rw [hc, div_mul_div_comm, mul_mul_mul_comm, Real.mul_self_sqrt hI.le, ← sq]
    ring
  have hw : SolvesLinear
      (fun z ↦ 4 * (I_E + 0) / (ε * ω) ^ 2 - 2 * (2 * 0 / (ε * ω) ^ 2) * cos (2 * z))
      (fun z ↦ sin (c * z)) := by
    refine solvesLinear_iff.mpr fun z ↦ ⟨by rw [hderiv]; exact hd z, ?_⟩
    rw [hderiv]
    refine ((((hasDerivAt_id' z).const_mul c).cos).mul_const c).congr_deriv ?_
    linear_combination (-sin (c * z)) * hcc
  -- the Mathieu-time characterization, with `w(z) = sin(2 √I_E z / (ε ω))`
  rw [(isSpike_iff_mathieu_eq_zero hεω hθ hθ0 hw (by simp)
    (by rw [hderiv]; simp [hcpos.ne'])).2 (π / √I_E)]
  have hz : ε * ω * (π / √I_E) / 2 = π / c := by
    rw [hc]
    field_simp
  rw [hz]
  refine ⟨⟨by positivity, by rw [mul_div_cancel₀ _ hcpos.ne', Real.sin_pi]⟩,
    fun z ⟨hz0, hwz⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hwz
  have hnpos : (0 : ℝ) < n := by
    have : 0 < (n : ℝ) * π := by rw [hn]; positivity
    exact pos_of_mul_pos_left this Real.pi_pos.le
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hnpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rw [div_le_iff₀ hcpos]
  nlinarith [Real.pi_pos]

end DomainsTest.Biology.Neuroscience.ThetaModulatedThetaNeuron
