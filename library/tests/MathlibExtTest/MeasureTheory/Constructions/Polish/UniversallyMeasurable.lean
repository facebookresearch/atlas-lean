/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.Polish.UniversallyMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Regression tests for the universal measurability of analytic sets -/

namespace MathlibExtTest.MeasureTheory.Constructions.Polish.UniversallyMeasurable

open _root_.MeasureTheory Set

section Polish

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {s : Set X}

-- The sets of the completion are the unions of a Borel set and a subset of a Borel null set.
example (hs : AnalyticSet s) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ B M N : Set X, MeasurableSet B ∧ MeasurableSet M ∧ μ M = 0 ∧ N ⊆ M ∧ s = B ∪ N := by
  obtain ⟨B, hBs, hB, hae⟩ := (hs.universallyMeasurable μ).exists_measurable_subset_ae_eq
  refine ⟨B, toMeasurable μ (s \ B), s \ B, hB, measurableSet_toMeasurable .., ?_,
    subset_toMeasurable .., (union_sdiff_cancel hBs).symm⟩
  rw [measure_toMeasurable]
  exact (ae_eq_set.mp hae).2

-- The universal σ-algebra is the intersection of the completions for all probability measures.
example (hs : AnalyticSet s) :
    MeasurableSet[⨅ μ : ProbabilityMeasure X,
      (inferInstance : MeasurableSpace (NullMeasurableSpace X (μ : Measure X)))] s :=
  MeasurableSpace.measurableSet_iInf.mpr fun μ ↦ hs.universallyMeasurable (μ : Measure X)

end Polish

-- Lebesgue measure is infinite: the projection of a Borel set of the plane is Lebesgue measurable.
example {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    NullMeasurableSet (Prod.fst '' B) (volume : Measure ℝ) :=
  (hB.analyticSet_image measurable_fst).nullMeasurableSet

-- The compact sets lie in the analytic set, which need not be measurable.
example {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : μ (Prod.fst '' B) ≠ 0) : ∃ K, K ⊆ Prod.fst '' B ∧ IsCompact K ∧ 0 < μ K :=
  (hB.analyticSet_image measurable_fst).exists_lt_isCompact (pos_iff_ne_zero.mpr h)

end MathlibExtTest.MeasureTheory.Constructions.Polish.UniversallyMeasurable
