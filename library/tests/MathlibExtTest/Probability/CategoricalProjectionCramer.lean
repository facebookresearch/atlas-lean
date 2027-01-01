/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CategoricalProjectionCramer
import Mathlib.Tactic

/-!
# Tests for the categorical projection and the Cramér distance

On the grid `0 < 1`:

* the projections of the point masses at `1/4` and `3/4` are at most as far apart as the point
  masses;
* for the point mass at `1/2`, carried by `[0, 1]`, and the point mass at `0`, on the grid, the
  Pythagorean identity holds, the projection is at most as far as the point mass at `0`, and the
  three distances are finite.

Every hypothesis of the theorems is proved for these examples.
-/

open MathlibExt.Analysis.Integration MathlibExt.Probability.CategoricalProjection
  MathlibExt.Probability.CramerDistance MeasureTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.CategoricalProjectionCramer

/-- The grid `0 < 1`, a partition of `[0, 1]`. -/
noncomputable abbrev grid2 : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i; simp
  first := rfl
  last := rfl

/-- The point mass at `y`, as a probability measure. -/
noncomputable def diracP (y : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac y, inferInstance⟩

example : cramerDistance (categoricalProj grid2 (diracP (1 / 4)))
    (categoricalProj grid2 (diracP (3 / 4))) ≤ cramerDistance (diracP (1 / 4)) (diracP (3 / 4)) :=
  cramerDistance_categoricalProj_le grid2 _ _

/-- The point mass at `1/2` is carried by `[0, 1]`. -/
theorem diracP_half_carried :
    ((diracP (1 / 2) : ProbabilityMeasure ℝ) : Measure ℝ) (Icc 0 1)ᶜ = 0 := by
  change Measure.dirac (1 / 2 : ℝ) (Icc 0 1)ᶜ = 0
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem (by norm_num)]

/-- The point mass at `0` is a law on the grid `0 < 1`. -/
theorem diracP_zero_mem : diracP 0 ∈ gridMeasures grid2 := by
  change Measure.dirac (0 : ℝ) (range grid2.points)ᶜ = 0
  rw [Measure.dirac_apply' _ (Set.finite_range _).measurableSet.compl,
    indicator_of_notMem (by simp only [mem_compl_iff, not_not]; exact ⟨0, rfl⟩)]

example : cramerDistance (diracP (1 / 2)) (diracP 0) ^ 2 =
    cramerDistance (diracP (1 / 2)) (categoricalProj grid2 (diracP (1 / 2))) ^ 2 +
      cramerDistance (categoricalProj grid2 (diracP (1 / 2))) (diracP 0) ^ 2 :=
  cramerDistance_sq_eq_add grid2 diracP_half_carried diracP_zero_mem

example : cramerDistance (diracP (1 / 2)) (categoricalProj grid2 (diracP (1 / 2))) ≤
    cramerDistance (diracP (1 / 2)) (diracP 0) :=
  (cramerDistance_categoricalProj_le_of_mem grid2 diracP_half_carried diracP_zero_mem).1

example : cramerDistance (diracP (1 / 2)) (diracP 0) < ∞ :=
  cramerDistance_lt_top zero_le_one diracP_half_carried
    (measure_compl_Icc_eq_zero_of_mem grid2 diracP_zero_mem)

end MathlibExtTest.Probability.CategoricalProjectionCramer
