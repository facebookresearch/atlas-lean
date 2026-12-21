/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.NoRadonNikodymDensity

open MeasureTheory Set
open scoped ENNReal

-- Nonzero mass at the infinite reference atom excludes each individual integrable candidate.
example (g : Bool → ℝ) (hg : Integrable g ((∞ : ℝ≥0∞) • Measure.dirac true)) :
    ((∞ : ℝ≥0∞) • Measure.dirac true).withDensityᵥ g ≠ VectorMeasure.dirac true (-2 : ℝ) := by
  intro he
  exact no_integrable_density_of_infinite_singleton _ _ (a := true) (by simp) (by simp)
    ⟨g, hg, he⟩

-- The condition on the target mass matters: zero really has an integrable density.
example : ∃ g : Unit → ℂ, Integrable g ((∞ : ℝ≥0∞) • Measure.dirac ()) ∧
    ((∞ : ℝ≥0∞) • Measure.dirac ()).withDensityᵥ g = 0 :=
  ⟨0, integrable_zero _ _ _, withDensityᵥ_zero⟩

-- Even a unit complex atom dominated by an s-finite reference can lack a density.
example : ∃ (μ : Measure Unit) (ν : ComplexMeasure Unit), SFinite μ ∧ ¬SigmaFinite μ ∧
    ν ≪ᵥ μ.toENNRealVectorMeasure ∧ ¬∃ h : Unit → ℂ, Integrable h μ ∧ μ.withDensityᵥ h = ν :=
  ⟨_, _, one_point_no_radonNikodym_density⟩

-- A represented vector measure with null point masses cannot be nonzero.
example (v : VectorMeasure ℝ (ℝ × ℝ)) (hv : ∀ x, v {x} = 0)
    (h : ℝ → ℝ × ℝ) (hi : Integrable h Measure.count) (he : Measure.count.withDensityᵥ h = v) :
    v = 0 := by
  by_contra hne
  exact (ac_count_no_density_of_null_singletons v hne hv).2 ⟨h, hi, he⟩

-- In the second example the target has mass one; the reference has no sigma-finite cover.
example : ∃ ν : ComplexMeasure ℝ, ν univ = 1 ∧ ¬SigmaFinite (Measure.count : Measure ℝ) ∧
    ν ≪ᵥ (Measure.count : Measure ℝ).toENNRealVectorMeasure ∧
      ¬∃ h : ℝ → ℂ, Integrable h Measure.count ∧ Measure.count.withDensityᵥ h = ν := by
  obtain ⟨hn, hu, hac, hno⟩ := lebesgue_unit_mass_no_counting_density
  exact ⟨_, hu, fun _ ↦ hn inferInstance, hac, hno⟩
