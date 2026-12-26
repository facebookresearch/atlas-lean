/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.ReporterDiffusionModel

open MeasureTheory ProbabilityTheory WantedExt.Biology.ReporterDiffusionModelWanted
open scoped NNReal

namespace DomainsTest.Biology.Transcriptomics.ReporterDiffusionModel

#check @reporterDiffusionModel

-- The characterization read off the bundle: a model forces positive rates and measurement
-- scales.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 mΩ) (τ : ℝ → ℝ) (α δm δp sM sP : ℝ)
    (M P WM WP : ℝ≥0 → Ω → ℝ)
    (h : (reporterDiffusionModel μ F τ α δm δp sM sP).1 M P WM WP) :
    0 < α ∧ 0 < δm ∧ 0 < δp ∧ 0 < sM ∧ 0 < sP := by
  have h' := ((reporterDiffusionModel μ F τ α δm δp sM sP).2 M P WM WP).1 h
  exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1⟩

end DomainsTest.Biology.Transcriptomics.ReporterDiffusionModel
