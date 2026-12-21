/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.HahnSpinEcho
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the Hahn spin echo

The pulse sequence of the statement is realized by a piecewise spin value, so its hypotheses can
all hold. For it and every probability measure of detunings, the spin values return to `1` at
`2 * τ`, and the relaxed echo of the statement has modulus `exp (-2)` for `τ = 1` and `T₂ = 1`.
The general form also takes `T₂ = -1`, which the statement excludes: the factor
`exp (-(2 * τ) / T₂)` is then `exp (2 * τ)`, and the echo has that modulus.
-/

namespace DomainsTest.Physics.HahnSpinEcho

open MeasureTheory Complex
open Domains.Physics.HahnSpinEcho

-- The spin values of the pulse sequence: free precession before `τ`, the conjugated value at `τ`
-- followed by free precession after it.
private noncomputable def echoModel (τ δ t : ℝ) : ℂ :=
  if t < τ then exp (↑(δ * t) * I)
  else (starRingEnd ℂ) (exp (↑(δ * τ) * I)) * exp (↑(δ * (t - τ)) * I)

private theorem echoModel_free (τ : ℝ) :
    ∀ δ t : ℝ, 0 ≤ t → t < τ → echoModel τ δ t = exp (↑(δ * t) * I) :=
  fun _ _ _ ht => by simp [echoModel, ht]

private theorem echoModel_pulse (τ : ℝ) :
    ∀ δ : ℝ, echoModel τ δ τ = (starRingEnd ℂ) (exp (↑(δ * τ) * I)) :=
  fun _ => by simp [echoModel]

private theorem echoModel_resume (τ : ℝ) :
    ∀ δ t : ℝ, τ ≤ t → echoModel τ δ t = echoModel τ δ τ * exp (↑(δ * (t - τ)) * I) :=
  fun _ _ ht => by simp [echoModel, not_lt.mpr ht]

-- Every spin of the model is back at `1` at `2 * τ`, whatever the distribution of detunings.
example (τ : ℝ) (hτ : 0 < τ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    echoModel τ δ (2 * τ) = 1 :=
  (spin_echo_refocusing (T₂ := 0) hτ μ (echoModel τ) (echoModel_free τ) (echoModel_pulse τ)
    (echoModel_resume τ)).2.1 δ

-- The relaxed echo of the statement, for `τ = 1` and `T₂ = 1`, detunings uniform on `[0, 1]`.
example : ‖∫ δ in Set.Icc (0 : ℝ) 1, (↑(Real.exp (-(2 * 1) / 1)) : ℂ) * echoModel 1 δ (2 * 1)‖ =
    Real.exp (-2) := by
  have hμ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have h := (WantedExt.Physics.hahn_spin_echo (T₂ := 1) one_pos one_pos
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (echoModel 1) (echoModel_free 1) (echoModel_pulse 1)
    (echoModel_resume 1)).2.2.2.2.2
  norm_num at h ⊢
  exact h

-- The general form takes `T₂ = -1`: the factor is `exp (2 * τ)`, and the echo has that modulus.
example (τ : ℝ) (hτ : 0 < τ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ‖∫ δ, (↑(Real.exp (2 * τ)) : ℂ) * echoModel τ δ (2 * τ) ∂μ‖ = Real.exp (2 * τ) := by
  have h := (spin_echo_refocusing (T₂ := -1) hτ μ (echoModel τ) (echoModel_free τ)
    (echoModel_pulse τ) (echoModel_resume τ)).2.2.2.2.2
  simpa [neg_div_neg_eq] using h

end DomainsTest.Physics.HahnSpinEcho
