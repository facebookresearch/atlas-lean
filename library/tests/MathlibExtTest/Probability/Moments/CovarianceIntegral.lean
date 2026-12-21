/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.CovarianceIntegral

/-! # Tests for `MathlibExt.Probability.Moments.CovarianceIntegral`

A process that does not depend on its index integrates to a multiple of one random variable, and
the formulas reduce to scaling the variance or the covariance by the masses of the measures.
-/

namespace MathlibExtTest.Probability.Moments.CovarianceIntegral

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A process constant in its index: the variance of its integral is `ν(univ)² Var[Z]`. -/
example (ν : Measure ℝ) [IsFiniteMeasure ν] {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ}
    (hC : ∀ ω, |Z ω| ≤ C) :
    Var[fun ω => ∫ _ : ℝ, Z ω ∂ν; μ] = ν.real Set.univ ^ 2 * Var[Z; μ] := by
  rw [variance_integral (X := fun _ => Z) (hZ.comp measurable_snd) (fun _ ω => hC ω),
    covariance_self hZ.aemeasurable]
  simp [sq]
  ring

/-- Two processes constant in their indices, integrated against measures of masses `ν₁(univ)`
and `ν₂(univ)`. -/
example (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {Z W : Ω → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) {C D : ℝ} (hC : ∀ ω, |Z ω| ≤ C)
    (hD : ∀ ω, |W ω| ≤ D) :
    cov[fun ω => ∫ _ : ℝ, Z ω ∂ν₁, fun ω => ∫ _ : ℝ, W ω ∂ν₂; μ] =
      ν₁.real Set.univ * ν₂.real Set.univ * cov[Z, W; μ] := by
  rw [covariance_integral_integral (X := fun _ => Z) (Y := fun _ => W) (hZ.comp measurable_snd)
    (hW.comp measurable_snd) (fun _ ω => hC ω) (fun _ ω => hD ω)]
  simp
  ring

end MathlibExtTest.Probability.Moments.CovarianceIntegral
