/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.SpinOrbitResonanceCapture
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for capture into spin–orbit resonance

With no torque and no resonance the motion is uniform: a satellite at rest stays bounded and a
moving one does not. On a circular orbit the synchronous coefficient is `1`, and the capture theorem
applies to the moments `1, 2, 3` with mean motion `1`, for which the resonance frequency is `1`. Its
two regimes are tested at the torque ratios `1 / 2` and `1`.
-/

open Filter MeasureTheory Set
open WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

namespace DomainsTest.EarthScience.SpinOrbitResonanceCapture

/-- Without torque and resonance, a satellite at rest is captured. -/
example : IsCapturedAt 0 0 0 0 := by
  intro γ w _ hw hγ hw'
  have hw0 : ∀ t, w t = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun t => (hw' t).differentiableAt)
      (fun t => by simp [(hw' t).deriv]) t 0, hw]
    simp
  refine ⟨|γ 0|, fun t _ => le_of_eq ?_⟩
  rw [is_const_of_deriv_eq_zero (fun t => (hγ t).differentiableAt)
    (fun t => by rw [(hγ t).deriv, hw0]) t 0]

/-- Without torque and resonance, a satellite that crosses the separatrix angle at unit speed is
not captured. -/
example : ¬IsCapturedAt 0 0 0 (1 / 2) := by
  intro h
  obtain ⟨B, hB⟩ := h (fun t => t - Real.pi / 2) (fun _ => 1) (by simp) (by norm_num)
    (fun t => (hasDerivAt_id t).sub_const _)
    (fun t => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp))
  have h1 := hB (|B| + Real.pi / 2 + 1) (by positivity)
  have h2 := le_abs_self (|B| + Real.pi / 2 + 1 - Real.pi / 2)
  have h3 := le_abs_self B
  linarith

/-- On a circular orbit the synchronous coefficient is `1`. -/
private theorem spinOrbitH_one_zero : spinOrbitH 1 0 = 1 := by
  have h : ∀ E : ℝ, (Real.cos E ^ 2 - Real.sin E ^ 2) * Real.cos (2 * E) +
      2 * Real.sin E * Real.cos E * Real.sin (2 * E) = 1 := fun E => by
    rw [← Real.cos_two_mul', ← Real.sin_two_mul, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  simp only [spinOrbitH, zero_mul, sub_zero, div_one, one_pow, one_mul, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_one, h, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp

private theorem frequency_eq_one :
    Real.sqrt (3 * (((2 : ℝ) - 1) / 3) * 1 ^ 2 * spinOrbitH 1 0) = 1 := by
  rw [spinOrbitH_one_zero]
  norm_num

/-- At the torque ratio `1 / 2` the capture probability tends to `1`. -/
example : Tendsto (fun ε => captureFraction 1 ε (ε / (1 / 2))) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have h := (goldreich_peale_spin_orbit_resonance_capture 1 2 3 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by norm_num)
    (by rw [spinOrbitH_one_zero]; norm_num)).2.1 (1 / 2) (by norm_num)
  rw [frequency_eq_one, ite_eq_left (by linarith [Real.pi_le_four])] at h
  simpa using h

/-- At the torque ratio `1` it tends to `2 / (1 + π / 2)`. -/
example : Tendsto (fun ε => captureFraction 1 ε ε) (nhdsWithin 0 (Ioi 0))
    (nhds (2 / (1 + Real.pi / 2))) := by
  have h := (goldreich_peale_spin_orbit_resonance_capture 1 2 3 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by norm_num)
    (by rw [spinOrbitH_one_zero]; norm_num)).2.1 1 (by norm_num)
  rw [frequency_eq_one, ite_eq_right (by linarith [Real.pi_gt_three])] at h
  simpa using h

/-- Without damping almost no energy offset is captured. -/
example : volume {δ | δ ∈ Ioc 0 (Real.pi * 1) ∧ IsCapturedAt 1 1 0 δ} = 0 := by
  have h := (goldreich_peale_spin_orbit_resonance_capture 1 2 3 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ (by norm_num)
    (by rw [spinOrbitH_one_zero]; norm_num)).2.2 1 (by norm_num)
  rwa [frequency_eq_one] at h

end DomainsTest.EarthScience.SpinOrbitResonanceCapture
