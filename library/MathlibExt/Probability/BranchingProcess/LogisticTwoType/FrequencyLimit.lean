/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.FiniteLaws

/-!
# Gillespie–Wright–Fisher limit of the two-type logistic branching process

Under the offspring scaling, positivity, and initial law assumptions below, the
localized observations admit subsequential limits solving the martingale problem.
Uniqueness of finite-dimensional distributions and the grid approximation then
give convergence of the original frequency paths on every positive finite horizon.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted

open MathlibExt.Probability.LogisticBranching

universe u

/-- **Gillespie–Wright–Fisher limit of the two-type logistic branching process** (Dai Pra and Kern
2026, Theorem 2; Kern 2025, Theorem 7.2). For each `K`, let `μp K` and `μm K` be finite measures on
`ℕ`, and run the two-type logistic branching process with mutation with offspring rate measures
`μp K`, `μm K`, competition parameter `m`, mutation parameters `θp`, `θm` and carrying capacity
`K` (`rateMeasure`) from an initial state `(n₊, n₋)` with law `ν K` (`law`). Assume that `m > 0`,
`vp > 0`, `vm > 0` and `η > 0`, that the mean net reproduction rates satisfy
`offspringMean (μp K) = m + sp / K + o(1 / K)` and `offspringMean (μm K) = m + sm / K + o(1 / K)`,
that `offspringSecondMoment (μp K) → vp` and `offspringSecondMoment (μm K) → vm`, that
`∑ᵢ i ^ (2 + η) μp K {i}` and `∑ᵢ i ^ (2 + η) μm K {i}` are bounded in `K`, and that the initial
state divided by `K` converges in law to `(1 - W₀, W₀)`, where `W₀` has law `ρ`.

Then the martingale problem for the Gillespie–Wright–Fisher generator with parameters
`m, sp, sm, vp, vm, θp, θm` (`IsGillespieWrightFisherSolution`) has a solution `W`, on some
probability space and for some filtration, whose initial value has law `ρ`. For every such
solution and every `T > 0`, the path on `[0, T]` of the fraction of type `-` at time `K t`
(`frequencyPath`) converges in law in the Skorokhod space `D([0, T])` to the path of `W` on
`[0, T]` (`restrictPath`). The squared noise coefficient of the limit is
`(m + vp w + vm (1 - w)) w (1 - w)`, as in Kern (2025, Eq. (7.7)) and in the proof of Dai Pra and
Kern (2026, Theorem 2), whose statement prints a minus sign before `(vp - vm) w² (1 - w)`. Dai Pra
and Kern state the convergence of `(n₊, n₋)(K t) / K` to `(1 - W, W)`, in `D([0, ∞), ℝ²)` (Kern
2025, Theorem 7.2). They also assume that `μp K` and `μm K` converge in total variation to limit
measures (Dai Pra and Kern 2026, Eq. (3); Kern 2025, (7.3)–(7.4)), which is not a hypothesis
here: Dai Pra and Kern use that assumption only in the proof of their Theorem 1, and Kern (2025,
Lemma 7.7) only to bound the total masses of `μp K` and `μm K`, which the hypotheses above bound,
since `μ {0} ≤ ∑ᵢ (i - 1)² μ {i}` and `μ {i ≥ 1} ≤ ∑ᵢ i ^ (2 + η) μ {i}`. -/
theorem tendstoInDistribution_frequencyPath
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
            P := by
  obtain ⟨C, hC⟩ := hmom
  let R : Regime :=
    { μp := μp, μm := μm, m := m, θp := θp, θm := θm, sp := sp, sm := sm, vp := vp, vm := vm
      ν := ν, ρ := ρ, hm := hm, hvp := hvp, hvm := hvm
      hp := ⟨hmeanp, hvarp, η, hη, C, fun K => (hC K).1⟩
      hn := ⟨hmeanm, hvarm, η, hη, C, fun K => (hC K).2⟩
      initial := hinit }
  constructor
  · obtain ⟨_, Ω, mΩ, P, hP, ℱ, W, _, hs, hρ, _⟩ := R.subsequence_solution tendsto_id
    exact ⟨Ω, mΩ, P, ℱ, W, hP, hs, hρ⟩
  intro Ω mΩ P hP ℱ W hs hρ T hT
  let Y : Realization.{u} R := { Ω := Ω, P := P, ℱ := ℱ, W := W, solution := hs, initial := hρ }
  exact Regime.FiniteConvergence.paths (R := R) (W := W) (k := id) Y.finiteConvergence
    tendsto_id Y.measurable Y.continuous hT

end WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted
