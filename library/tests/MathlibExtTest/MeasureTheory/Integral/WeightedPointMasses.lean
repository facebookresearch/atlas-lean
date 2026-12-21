/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.WeightedPointMasses
import Mathlib.Analysis.Real.Cardinality

open Set MeasureTheory Function
open scoped ENNReal

-- The same point can occur at two indices; the weights are not required to sum to one.
example (w : Fin 2 → ℝ≥0∞) (f : Bool → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.sum (fun i ↦ w i • Measure.dirac true)) =
      ∑' i, w i * f true :=
  lintegral_weighted_point_masses_of_measurable (fun _ ↦ true) w hf

-- A zero weight does not contribute even when the function is infinite at that point.
example : ∫⁻ _ : Unit, (∞ : ℝ≥0∞) ∂(Measure.sum (fun _ : Unit ↦ (0 : ℝ≥0∞) • Measure.dirac ())) =
    ∑' _ : Unit, (0 : ℝ≥0∞) * ∞ :=
  lintegral_weighted_point_masses (fun _ : Unit ↦ ()) (fun _ ↦ 0) (fun _ ↦ ∞)

-- The setwise specification on the power set suffices, without a Dirac-sum hypothesis.
example (μ : Measure Bool)
    (hμ : ∀ E : Set Bool, μ E = ∑' b : E, (if b.val then (2 : ℝ≥0∞) else 3)) :
    ∫⁻ b, (if b then (5 : ℝ≥0∞) else 1) ∂μ = 13 := by
  rw [lintegral_weighted_counting_of_apply (fun b : Bool ↦ if b then 2 else 3)
    (fun b : Bool ↦ if b then 5 else 1) μ hμ]
  norm_num [tsum_fintype, Fintype.sum_bool]

-- On the reals uncountably many nonzero weights rule out s-finiteness, even if they are all one.
example : ¬SFinite (Measure.sum (fun x : ℝ ↦ (1 : ℝ≥0∞) • Measure.dirac x)) := by
  intro h
  have hc := (sFinite_weighted_counting_iff (fun _ : ℝ ↦ (1 : ℝ≥0∞))).mp h
  exact Cardinal.not_countable_real (by simpa [support] using hc)

-- A single infinite atom is s-finite, but cannot be covered by sets of finite mass.
example : SFinite (Measure.sum (fun x : Unit ↦ (∞ : ℝ≥0∞) • Measure.dirac x)) ∧
    ¬SigmaFinite (Measure.sum (fun x : Unit ↦ (∞ : ℝ≥0∞) • Measure.dirac x)) := by
  constructor
  · exact (sFinite_weighted_counting_iff _).mpr (to_countable _)
  · intro h
    exact (sigmaFinite_weighted_counting_iff _ |>.mp h).2 () rfl

-- A countably infinite collection of finite point weights gives a σ-finite measure.
example : SigmaFinite (Measure.sum (fun x : ℕ ↦ (x : ℝ≥0∞) • Measure.dirac x)) :=
  (sigmaFinite_weighted_counting_iff _).mpr ⟨to_countable _, fun _ ↦ by simp⟩
