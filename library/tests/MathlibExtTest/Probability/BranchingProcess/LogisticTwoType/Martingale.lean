/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Martingale

/-! Test the converse for the natural filtration and the compensated value at zero. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    R.compensated W f 0 ω = 0 := by simp [Regime.compensated]

example (R : Regime) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (W t))
    (h : IsGillespieWrightFisherSolution R.m R.sp R.sm R.vp R.vm R.θp R.θm
      (Filtration.natural W hm) P W) : R.Equations P W :=
  Regime.equations_of_solution h

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
