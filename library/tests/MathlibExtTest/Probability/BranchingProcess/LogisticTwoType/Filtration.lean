/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Filtration

/-! Test the finite observation criterion on a constant martingale. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (W t)) :
    Martingale (fun _ _ => (2 : ℝ)) (Filtration.natural W hm) P := by
  refine martingale_of_observations hm (fun _ => stronglyMeasurable_const)
    (fun _ => integrable_const _) ?_
  intro s t hst ι _ r G hr hg
  simp

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
