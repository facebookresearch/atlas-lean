/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.CoalescingBrownianInterior

/-! # Boundary cases for the mean length of an interior branch -/

open MeasureTheory ProbabilityTheory.CoalescingBrownian
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The smallest possible row: the run's two endpoints coincide.
example (D : Drivers 3 P) : (∫⁻ ω, D.branchLength .line 1 1 ω ∂P) = 1 / (3 : ℝ≥0∞) ^ 2 := by
  simpa using interior_branch_mean (i := 1) (m := 1) D (by decide) (by decide) (by decide)

-- A maximal interior run has the same mean as the rightmost interior singleton.
example (D : Drivers 5 P) :
    (∫⁻ ω, D.branchLength .line 1 3 ω ∂P) = ∫⁻ ω, D.branchLength .line 3 1 ω ∂P := by
  rw [interior_branch_mean D (by decide) (by decide) (by decide),
    interior_branch_mean D (by decide) (by decide) (by decide)]
