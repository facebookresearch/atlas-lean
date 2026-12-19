/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KolmogorovDistance

/-! # Tests for the Kolmogorov distance -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

example (P : ProbabilityMeasure ℝ) : kolmogorovDistance P P = 0 := by
  simp [kolmogorovDistance]

-- The threshold zero separates the two point masses completely.
example :
    kolmogorovDistance ⟨Measure.dirac 0, inferInstance⟩ ⟨Measure.dirac 1, inferInstance⟩ = 1 := by
  unfold kolmogorovDistance
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (cdf_nonneg _ x)).trans (cdf_le_one _ x),
        (sub_le_self _ (cdf_nonneg _ x)).trans (cdf_le_one _ x)⟩
  · refine le_iSup_of_le (0 : ℝ) ?_
    change 1 ≤ edist (cdf (Measure.dirac 0) 0) (cdf (Measure.dirac 1) 0)
    simp [cdf_eq_real, measureReal_def, edist_dist]
