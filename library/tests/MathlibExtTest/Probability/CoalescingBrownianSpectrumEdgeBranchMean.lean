/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.CoalescingBrownianSpectrumEdgeBranchMean

/-! # Infinite mean for both size-three edge branches in a four-driver row -/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory ProbabilityTheory.CoalescingBrownian
open scoped ENNReal NNReal

private theorem four_driver_edges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) :
    let Q := Measure.pi fun _ : Fin 4 => P
    let D := Drivers.ofProduct hB hBm 4
    (∫⁻ ω, D.branchLength .line 0 3 ω ∂Q) = ⊤ ∧
      (∫⁻ ω, D.branchLength .line 1 3 ω ∂Q) = ⊤ ∧
      (∫⁻ ω, D.branchLength .line 2 3 ω ∂Q) = 0 ∧
      (∫⁻ ω, D.totalLength .line 3 ω ∂Q) = ⊤ := by
  intro Q D
  have h := edge_branch_mean (m := 3) D (by decide) (by decide)
  refine ⟨h.1, h.2, ?_, D.total_mean_of_edge_mean (by decide) h.1⟩
  simp only [D.branchLength_overhang (show 4 < 2 + 3 by decide), lintegral_zero]
