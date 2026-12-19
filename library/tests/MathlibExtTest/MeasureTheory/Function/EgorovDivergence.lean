/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.EgorovDivergence

open Set MeasureTheory Filter
open scoped Topology

-- The same good set works for a countable unbounded family of thresholds.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} (hm : ∀ n, Measurable (f n)) (h : ∀ x, Tendsto (fun n ↦ f n x) atTop atTop) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ < 1 ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ E, k + (1 : ℝ) < f n x := by
  obtain ⟨E, hE, hμ, hu⟩ := exists_uniformly_gt_on_of_tendsto_atTop (μ := μ) hm h
    (show (0 : ℝ) < 1 by norm_num)
  exact ⟨E, hE, by simpa using hμ, fun k ↦ hu _ (by positivity)⟩

-- A concrete divergent sequence on a one-point probability space.
example : ∃ E : Set Unit, MeasurableSet E ∧ (Measure.dirac ()) Eᶜ < 1 ∧
    ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, ∀ _x ∈ E, t < (n : ℝ) := by
  simpa using exists_uniformly_gt_on_of_tendsto_atTop (μ := Measure.dirac ())
    (f := fun n (_ : Unit) ↦ (n : ℝ)) (fun _ ↦ measurable_const)
    (fun _ ↦ tendsto_natCast_atTop_atTop) (show (0 : ℝ) < 1 by norm_num)

-- An explicitly decreasing sequence tests the negative-infinity direction.
example : ∃ E : Set Unit, MeasurableSet E ∧ (Measure.dirac ()) Eᶜ < 1 ∧
    ∀ t : ℝ, t < 0 → ∀ᶠ n : ℕ in atTop, ∀ _x ∈ E, -(n : ℝ) < t := by
  simpa using exists_uniformly_lt_on_of_tendsto_atBot (μ := Measure.dirac ())
    (f := fun n (_ : Unit) ↦ -(n : ℝ)) (fun _ ↦ measurable_const)
    (fun _ ↦ tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (show (0 : ℝ) < 1 by norm_num)

-- The moving spike really does vanish at each fixed point (in particular at zero).
example : Tendsto (fun n : ℕ ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) 0) atTop (𝓝 0) :=
  counting_measure_not_almost_uniform.1 0

-- Even taking the entire counting-measure space does not give uniform convergence.
example : ¬ TendstoUniformlyOn (fun n : ℕ ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)))
    (fun _ ↦ 0) atTop univ :=
  counting_measure_not_almost_uniform.2 _ (by simp)
