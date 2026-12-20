/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen
import Mathlib.Tactic.NormNum

@[expose] public section

open Complex MeasureTheory
open scoped Real
open Domains.Biology.Neuroscience.ThetaNeuronOttAntonsen

-- Reuse the existing first-moment theorem at the density's conjugate parameter.
example {z : ℂ} (hz : ‖z‖ < 1) :
    localOrder (WantedExt.Biology.Neuroscience.OttAntonsenWanted.poissonDensity
      ((starRingEnd ℂ) z)) = z := by
  simpa only [localOrder, conj_conj] using
    (Domains.Biology.Neuroscience.OttAntonsenDensity.poissonDensity_moments
      ((starRingEnd ℂ) z) (by simpa using hz)).2.2

-- An analytic frequency profile with a nonconstant boundary trace averages to its center.
example (b : ℝ) (γ : {r : ℝ // 0 < r}) :
    populationOrder b γ (fun w ↦ 1 + w ^ 2) = 1 := by
  have h : Differentiable ℂ (fun w : ℂ ↦ 1 + w ^ 2) := by fun_prop
  rw [populationOrder_eq_upper_pole b γ h.diffContOnCl]
  simp [frequencyDisk]

-- Outside the disk the algebraic real component is negative, not a physical firing rate.
example : (rateVoltage 2).re = -(1 / 3) := by
  rw [(rateVoltage_components 2).1]
  norm_num [← normSq_eq_norm_sq, Complex.normSq_apply]

-- One cell at rest sees its own phase through the kernel at zero.
example (A θ : ℝ) : ringInput (cosineKernel A) 1 (fun _ : Fin 1 ↦ θ) 0 =
    (1 + A) * pulse 1 θ := by
  simp [ringInput, cosineKernel]
  field_simp

-- Nonreal input distinguishes the two conjugation conventions in the voltage.
example : (rateVoltage (I / 2)).re = 3 / 5 ∧ (rateVoltage (I / 2)).im = 4 / 5 := by
  norm_num [rateVoltage, Complex.div_re, Complex.div_im, Complex.normSq_apply]

-- Synchronized neurons at zero phase have no input for a positive pulse exponent.
example (n : ℕ) : meanPulse (n + 1) 1 = 0 := by
  simpa [pulse] using meanPulse_on_circle (n + 1) 0

example (b x : ℝ) : ringConvolution (cosineKernel 0) (fun _ ↦ b) x = b := by
  simp [ringConvolution, cosineKernel, intervalIntegral.integral_const]
  field_simp

-- At z = −1 the input and heterogeneity vanish from the order drift, not the drift itself.
example (A η₀ κ : ℝ) (γ : {r : ℝ // 0 < r}) (n : ℕ) (x : ℝ) :
    field (cosineKernel A) n η₀ κ γ (fun _ ↦ -1) x = -2 * I := by
  norm_num [field]
  ring

-- Computing the neighborhood mean over one cell recovers that cell's phasor.
example (θ : Fin 3 → ℝ) (j : Fin 3) :
    neighborhoodOrder θ {j} = exp (θ j * I) := by simp [neighborhoodOrder]

-- The second harmonic matters on the imaginary axis: H₂(i) = 2/3.
example : meanPulse 2 I = 2 / 3 := by
  have h := congrArg Complex.re (meanPulse_two I)
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    pow_two] at h ⊢
  linarith
