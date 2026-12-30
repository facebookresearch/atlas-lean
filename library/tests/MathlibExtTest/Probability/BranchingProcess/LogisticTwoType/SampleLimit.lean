/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.SampleLimit

/-! Extract finite laws on the sequence of even capacities. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

example (R : Regime) :
    ∃ (l : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ), StrictMono l ∧
      R.FiniteConvergence (fun n => 2 * l n) P W := by
  have hk : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  obtain ⟨l, Ω, m, P, hP, W, hl, _, _, h⟩ := R.subsequence_finite hk
  exact ⟨l, Ω, m, P, hP, W, hl, h⟩

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
