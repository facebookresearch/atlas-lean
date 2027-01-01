/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.FrequencyLimit

/-! Check both conclusions together, with a universe-polymorphic second part. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.LogisticTwoType

open MathlibExt.Probability.LogisticBranching

universe u

example
    (μp μm : ℕ → Measure ℕ) [∀ K, IsFiniteMeasure (μp K)] [∀ K, IsFiniteMeasure (μm K)]
    (m θp θm : ℝ≥0) (sp sm vp vm η : ℝ) (hm : 0 < m) (hvp : 0 < vp) (hvm : 0 < vm)
    (hη : 0 < η)
    (hmeanp : Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (μp K) - m)) atTop (𝓝 sp))
    (hmeanm : Tendsto (fun K : ℕ => (K : ℝ) * (offspringMean (μm K) - m)) atTop (𝓝 sm))
    (hvarp : Tendsto (fun K => offspringSecondMoment (μp K)) atTop (𝓝 vp))
    (hvarm : Tendsto (fun K => offspringSecondMoment (μm K)) atTop (𝓝 vm))
    (hmom : ∃ C : ℝ≥0, ∀ K, ∫⁻ i, (i : ℝ≥0∞) ^ (2 + η) ∂μp K ≤ C ∧
      ∫⁻ i, (i : ℝ≥0∞) ^ (2 + η) ∂μm K ≤ C)
    (ν : ℕ → Measure (ℕ × ℕ)) [∀ K, IsProbabilityMeasure (ν K)] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ]
    (hinit : TendstoInDistribution (fun (K : ℕ) (x : ℕ × ℕ) => ((x.1 : ℝ) / K, (x.2 : ℝ) / K))
      atTop (fun w => (1 - w, w)) ν ρ) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹_›)
        (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
        IsGillespieWrightFisherSolution m sp sm vp vm θp θm ℱ P W ∧ P.map (W 0) = ρ) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ),
        IsGillespieWrightFisherSolution m sp sm vp vm θp θm ℱ P W → P.map (W 0) = ρ →
        ∀ T : ℝ, 0 < T →
          TendstoInDistribution
            (fun K => frequencyPath (rateMeasure (μp K) (μm K) m θp θm K) K T) atTop
            (fun ω => restrictPath T W ω) (fun K => law (rateMeasure (μp K) (μm K) m θp θm K) (ν K))
            P :=
  WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted.tendstoInDistribution_frequencyPath
    μp μm m θp θm sp sm vp vm η hm hvp hvm hη hmeanp hmeanm hvarp hvarm hmom ν ρ hinit

end MathlibExtTest.Probability.BranchingProcess.LogisticTwoType
