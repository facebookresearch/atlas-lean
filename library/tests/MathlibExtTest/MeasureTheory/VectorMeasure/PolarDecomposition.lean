/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.VectorMeasure.PolarDecomposition

/-! # Checks for polar densities of scalar measures -/

open MeasureTheory Measure VectorMeasure

-- Reconstruction still gives the zero measure with zero reference measure.
example : (0 : Measure Bool).withDensityᵥ
    ((0 : ComplexMeasure Bool).rnDeriv (0 : Measure Bool)) = 0 :=
  ComplexMeasure.withDensityᵥ_rnDeriv_eq 0 0 (VectorMeasure.AbsolutelyContinuous.zero _)

-- The sign is defined also at the other point, not just at the atom carrying the negative mass.
example : ∃ h : Bool → ℝ, |h false| = 1 ∧
    (VectorMeasure.dirac true (-3 : ℝ)).variation.withDensityᵥ h =
      VectorMeasure.dirac true (-3) := by
  obtain ⟨h, _, hu, he⟩ := SignedMeasure.exists_sign_density_variation
    (VectorMeasure.dirac true (-3 : ℝ))
  exact ⟨h, hu false, he⟩

-- A genuinely imaginary mass admits a unit-circle density on the entire two-point space.
example : ∃ h : Bool → ℂ, Measurable h ∧ ‖h false‖ = 1 ∧ ‖h true‖ = 1 ∧
    (VectorMeasure.dirac false Complex.I).variation.withDensityᵥ h =
      VectorMeasure.dirac false Complex.I := by
  obtain ⟨h, hm, hu, he⟩ := ComplexMeasure.exists_unit_density_variation
    (VectorMeasure.dirac false Complex.I)
  exact ⟨h, hm, hu false, hu true, he⟩
