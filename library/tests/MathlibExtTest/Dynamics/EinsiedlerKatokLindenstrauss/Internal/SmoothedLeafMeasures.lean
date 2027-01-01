/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures

namespace MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures

-- The smoothed measure has the mass of `μ` times the length of the time interval.
example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {φ : ℝ → α → α}
    (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) :
    orbitMeasure μ φ L Set.univ = μ Set.univ * ENNReal.ofReal L := by
  rw [orbitMeasure, Measure.map_apply (hφ.prodMk measurable_snd) MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]

/-- The translation flow on the line is measurable. -/
private theorem measurable_translation : Measurable fun p : ℝ × ℝ ↦ p.2 + p.1 := by fun_prop

-- For the translation flow and the Dirac mass at `0`, the averaged leaf measure at `0` charges only
-- the time `0`.
example (L : ℝ) :
    avgLeaf (Measure.dirac (0 : ℝ)) (φ := fun r x ↦ r + x) measurable_translation L 0 {0}ᶜ = 0 := by
  have h := ae_avgLeaf_mem (μ := Measure.dirac (0 : ℝ)) (φ := fun r x ↦ r + x)
    measurable_translation zero_add (fun r r' x ↦ (add_assoc r r' x).symm) L
    (measurableSet_singleton 0) (by simp)
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  convert h using 2
  ext s
  simp

end MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures
