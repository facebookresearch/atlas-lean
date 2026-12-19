/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.CommonIntegrableTransform
import Mathlib.MeasureTheory.Measure.Count

open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

-- Two unrelated tests get the very same transform; it is positive away from zero.
example {μ : Measure ℝ} [IsFiniteMeasure μ] (u v : ℝ → ℝ≥0)
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∃ g : ℝ≥0 → ℝ≥0, g 0 = 0 ∧ 0 < g 1 ∧ Tendsto g atTop atTop ∧
      Integrable (fun x ↦ (g (u x) : ℝ)) μ ∧ Integrable (fun x ↦ (g (v x) : ℝ)) μ := by
  let f (n : ℕ) := if n = 0 then u else v
  have hm (n : ℕ) : AEMeasurable (f n) μ := by by_cases h : n = 0 <;> simp [f, h, hu, hv]
  obtain ⟨g, _, hs, h0, ht, hi⟩ := exists_common_integrable_increasing_transform hm
  exact ⟨g, h0, h0 ▸ hs zero_lt_one, ht, by simpa [f] using hi 0, by simpa [f] using hi 1⟩

-- The forward implication includes the zero-measure edge case without needing integrability of f.
example (f : ℝ → ℝ≥0) (hf : Measurable f) : ∃ g : ℝ≥0 → ℝ≥0, Continuous g ∧ StrictMono g ∧
    Tendsto g atTop atTop ∧ Integrable (fun x ↦ (g (f x) : ℝ)) (0 : Measure ℝ) :=
  (isFiniteMeasure_iff_integrable_increasing_transform (0 : Measure ℝ)).mp inferInstance f hf

-- Infinite counting measure cannot have the transform property for all measurable functions.
example : ¬∀ f : ℕ → ℝ≥0, Measurable f → ∃ g : ℝ≥0 → ℝ≥0, Continuous g ∧ StrictMono g ∧
    Tendsto g atTop atTop ∧ Integrable (fun x ↦ (g (f x) : ℝ)) Measure.count := by
  intro h
  have hi := (isFiniteMeasure_iff_integrable_increasing_transform (Measure.count : Measure ℕ)).mpr h
  have hv := hi.measure_univ_lt_top
  simp [Measure.count_univ] at hv
