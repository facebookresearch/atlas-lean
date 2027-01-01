/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CategoricalProjectionMean
import Mathlib.Tactic

/-!
# Tests for the mean of the categorical projection

* On the grid `0 < 1`, the projection of the point mass at `1/2` has mean `1/2`.
* On the grid `0 < 1 < 3`, the hat functions interpolate the identity at `2`.

Every hypothesis of the theorems is proved for these examples.
-/

open MathlibExt.Analysis.Integration MathlibExt.Probability.CategoricalProjection MeasureTheory Set

namespace MathlibExtTest.Probability.CategoricalProjectionMean

/-- The grid `0 < 1`, a partition of `[0, 1]`. -/
noncomputable abbrev grid2 : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i; simp
  first := rfl
  last := rfl

/-- The unevenly spaced grid `0 < 1 < 3`, a partition of `[0, 3]`. -/
noncomputable abbrev grid3 : Partition 0 3 where
  n := 2
  points := ![0, 1, 3]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num
  first := rfl
  last := rfl

/-- The point mass at `y`, as a probability measure. -/
noncomputable def diracP (y : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac y, inferInstance⟩

example : ∫ t, t ∂(categoricalProj grid2 (diracP (1 / 2)) : Measure ℝ) = 1 / 2 := by
  have hc : ((diracP (1 / 2) : ProbabilityMeasure ℝ) : Measure ℝ) (Icc 0 1)ᶜ = 0 := by
    change Measure.dirac (1 / 2 : ℝ) (Icc 0 1)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem (by norm_num)]
  rw [integral_categoricalProj grid2 hc]
  change ∫ w, w ∂(Measure.dirac (1 / 2 : ℝ)) = 1 / 2
  rw [integral_dirac]

example : ∑ i, grid3.points i * gridHat grid3 i 2 = 2 :=
  sum_points_mul_gridHat grid3 (by norm_num)

end MathlibExtTest.Probability.CategoricalProjectionMean
