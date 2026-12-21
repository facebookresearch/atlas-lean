/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.SingularDensities

open MeasureTheory Set Filter
open scoped ENNReal

-- Testing all sets on a single atom determines the value there.
example (g : Bool → ℝ × ℝ)
    (hz : ∀ T ⊆ (univ : Set Bool), MeasurableSet T → (Measure.dirac true).withDensityᵥ g T = 0) :
    g true = 0 := by
  have h := (withDensityᵥ_null_subsets_iff_ae_zero (integrable_dirac (by simp))
    MeasurableSet.univ).mp hz
  simpa [Filter.EventuallyEq] using h

-- No support condition at all is needed for vanishing on subsets of the empty set.
example (μ : Measure Bool) (g : Bool → ℝ) (hg : Integrable g μ) :
    ∀ T ⊆ (∅ : Set Bool), MeasurableSet T → μ.withDensityᵥ g T = 0 := by
  apply (withDensityᵥ_null_subsets_iff_ae_zero hg MeasurableSet.empty).mpr
  simp [Filter.EventuallyEq]

-- Different target spaces are allowed; under a Dirac measure only values at its atom matter.
example (g : Bool → ℝ × ℝ) (h : Bool → ℂ) :
    (Measure.dirac false).withDensityᵥ g ⟂ᵥ (Measure.dirac false).withDensityᵥ h ↔
      g false = 0 ∨ h false = 0 := by
  rw [withDensityᵥ_mutuallySingular_iff_ae_zero_or (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp

-- For complex densities the product condition is necessary at a shared atom.
example (g h : Bool → ℂ) (hs : (Measure.dirac true).withDensityᵥ g ⟂ᵥ
    (Measure.dirac true).withDensityᵥ h) : g true * h true = 0 := by
  have hz := (withDensityᵥ_mutuallySingular_iff_mul_ae_zero (g := g) (h := h)
    Measurable.of_discrete Measurable.of_discrete (by simp) (by simp)).mp hs
  simpa using hz

-- Conversely, a zero factor at that atom suffices, even with unrestricted values elsewhere.
example (g h : Bool → ℂ) (hz : g true = 0) :
    (Measure.dirac true).withDensityᵥ g ⟂ᵥ (Measure.dirac true).withDensityᵥ h := by
  apply (withDensityᵥ_mutuallySingular_iff_mul_ae_zero Measurable.of_discrete Measurable.of_discrete
    (by simp) (by simp)).mpr
  simp [hz]
