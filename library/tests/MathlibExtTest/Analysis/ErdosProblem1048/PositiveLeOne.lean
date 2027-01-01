/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.PositiveLeOne

/-!
# Tests for the large open lemniscate component in Erdős problem 1048
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.PositiveLeOne

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

/-- At `r = 1`, the origin need not belong to the strict sublevel set. -/
example : 0 ∉ openLevelSet (X - C 1) := by
  simp [openLevelSet]

/-- The component bound still holds for this root on the unit circle. -/
example : ∃ z ∈ openLevelSet (X - C 1),
    1 < Metric.ediam (connectedComponentIn (openLevelSet (X - C 1)) z) := by
  simpa [← one_add_one_eq_two] using
    positiveLeOne_holds 1 one_pos le_rfl (X - C 1) (monic_X_sub_C _)
      (by rw [degree_X_sub_C]) (by rw [roots_X_sub_C]; simp)

/-- A root at zero permits arbitrarily small positive radii. -/
example (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : ∃ z ∈ openLevelSet X,
    ENNReal.ofReal (2 - r) < Metric.ediam (connectedComponentIn (openLevelSet X) z) :=
  positiveLeOne_holds r hr hr' X monic_X (by simp) (by simpa using hr.le)

end MathlibExtTest.Analysis.ErdosProblem1048.PositiveLeOne
