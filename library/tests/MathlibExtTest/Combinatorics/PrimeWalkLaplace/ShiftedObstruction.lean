/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.ShiftedObstruction

/-!
# A point mass at the unit
-/

open MathlibExt.Combinatorics.PrimeWalk MeasureTheory

example : 0 ≤ (1 : ℝ) := by
  apply shifted_moment_nonneg (μ := Measure.dirac 1) (e := 2) (.inr rfl)
  intro p _
  simp [integral_dirac, wave]
