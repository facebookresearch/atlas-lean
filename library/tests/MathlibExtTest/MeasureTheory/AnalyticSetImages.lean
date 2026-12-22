/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.AnalyticSetImages
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Order.Field

/-! # Regression tests for Borel images and preimages of analytic sets -/

namespace MathlibExtTest.MeasureTheory.AnalyticSetImages

open _root_.MeasureTheory Set

private noncomputable def spike : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ => 1)

private theorem measurable_spike : Measurable spike :=
  measurable_const.indicator (measurableSet_singleton 0)

private theorem preimage_pos : spike ⁻¹' Ioi (0 : ℝ) = {0} := by
  ext x
  change 0 < spike x ↔ x ∈ ({0} : Set ℝ)
  by_cases hx : x ∈ ({0} : Set ℝ) <;> simp [spike, hx]

-- Both analytic-set results apply even though this Borel map is discontinuous.
example : ¬ Continuous spike := by
  intro hc
  exact not_isOpen_singleton (0 : ℝ) (preimage_pos ▸ isOpen_Ioi.preimage hc)

example : AnalyticSet (spike '' Icc 0 1) :=
  (analyticSet_image_preimage_of_measurable measurable_spike).1 isClosed_Icc.measurableSet.analyticSet

example : AnalyticSet (spike ⁻¹' Ioi 0) :=
  (analyticSet_image_preimage_of_measurable measurable_spike).2 isOpen_Ioi.measurableSet.analyticSet

end MathlibExtTest.MeasureTheory.AnalyticSetImages
