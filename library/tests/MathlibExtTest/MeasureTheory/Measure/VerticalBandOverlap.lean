/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.VerticalBandOverlap
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set VerticalBandOverlap
open scoped ENNReal

-- Lebl II, Exercise 10.3.7: the hypothesis is local to U; nothing is required outside it.
example {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f U) : volume (U.graphOn f) = 0 := by
  classical
  let g := U.piecewise f (fun _ => 0)
  have hg : Measurable g := hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  apply measure_mono_null (t := U.graphOn g) _ (graph_null volume hg U)
  intro p hp
  obtain ⟨hx, he⟩ := mem_graphOn.mp hp
  exact mem_graphOn.mpr ⟨hx, by simpa [g, Set.piecewise, hx] using he⟩

-- Bands based two units apart have overlap one at width three and none at width two.
example : let μ := Measure.dirac (0 : ℝ)
    let V := fun w : ℝ => (μ.prod volume)
      (regionBetween (fun _ => (0 : ℝ)) (fun _ : ℝ => 0+w) univ ∩
       regionBetween (fun _ => (2 : ℝ)) (fun _ : ℝ => 2+w) univ)
    V 3 = 1 ∧ V 2 = 0 := by
  dsimp only
  constructor <;> rw [band_intersection _ measurable_const measurable_const MeasurableSet.univ] <;>
    norm_num

-- At the atomic separation the right and left derivatives are genuinely different.
example : let μ := Measure.dirac (0 : ℝ)
    let V := fun w : ℝ => (μ.prod volume).real
      (regionBetween (fun _ => (0 : ℝ)) (fun _ : ℝ => 0+w) univ ∩
       regionBetween (fun _ => (2 : ℝ)) (fun _ : ℝ => 2+w) univ)
    HasDerivWithinAt V 1 (Ioi 2) 2 ∧ HasDerivWithinAt V 0 (Iio 2) 2 ∧
      ¬ DifferentiableAt ℝ V 2 ∧ DifferentiableAt ℝ V 3 := by
  let μ := Measure.dirac (0 : ℝ)
  have H := overlap_slopes μ (f := fun _ => 0) (g := fun _ => 2) measurable_const measurable_const 2
  have hc (w : ℝ) := differentiable_iff μ (f := fun _ => 0) (g := fun _ => 2)
    measurable_const measurable_const w
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [μ, measureReal_def] using H.1
  · simpa [μ, measureReal_def] using H.2
  · rw [hc]; norm_num [μ]
  · rw [hc]; norm_num
