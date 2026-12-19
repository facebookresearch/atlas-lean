/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.JointConvexityKL

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

-- At weight zero, a divergent unused pair does not contaminate the bound.
example {Ω : Type*} [MeasurableSpace Ω] (μ ν ρ σ : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] : klDiv (0 • μ + (1 : ℝ≥0) • ρ) (0 • ν + (1 : ℝ≥0) • σ) ≤
      (0 : ℝ≥0∞) * klDiv μ ν + 1 * klDiv ρ σ := by
  simpa using klDiv_joint_convex μ ν ρ σ 0 1 (by simp)
