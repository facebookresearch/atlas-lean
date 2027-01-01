/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Extension

/-! Test moment convergence without assuming the polynomial bounded on the real line. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) (k : ℕ → ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (h : R.FiniteConvergence k P W)
    (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => ∫ ω, R.localized (k j) 1 ω ^ 3 ∂R.inputs (k j)) atTop
      (𝓝 (∫ ω, W 1 ω ^ 3 ∂P)) :=
  h.integral hw (fun _ : Unit => 1) (G := fun z => z () ^ 3) (by fun_prop)

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
