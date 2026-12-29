/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Transfer

/-! Check the path implication on the full sequence at horizon one. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (h : R.FiniteConvergence id P W) :
    TendstoInDistribution (fun K => frequencyPath (R.rates K) K 1) atTop
      (restrictPath 1 W) R.inputs P :=
  h.paths tendsto_id hm hc zero_lt_one

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
