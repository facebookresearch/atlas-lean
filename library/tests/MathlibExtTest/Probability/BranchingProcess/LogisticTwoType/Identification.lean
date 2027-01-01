/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Identification

/-! Use an earlier observation as multiplier and the identity as test. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (h : R.Equations P W) (s t : ℝ≥0)
    (hst : s ≤ t) :
    (∫ ω, W s ω * (W t ω - W s ω) ∂P) =
      ∫ u in Set.Ioc (s : ℝ) t, ∫ ω, W s ω * R.generator id (W u.toNNReal ω) ∂P :=
  h (r := fun _ : Unit => s) (G := fun z => z ()) (fun _ => le_rfl)
    (continuous_apply ()) hst contDiff_id

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
