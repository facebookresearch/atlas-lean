/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SuccessiveNeutralMutationMoran
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

/-!
# Sequential fixation limit of the waiting time for `m` mutations

In the Moran model with successive neutral mutations
(`Domains/Biology/PopulationGenetics/SuccessiveNeutralMutationMoran`: the generator
`moranGenerator`, the trajectory laws `IsMoranLaw` and the first appearance time `waitingTime`
of type `m`), let all `m` mutation rates equal `μ > 0`, with `μ` depending on the population
size `N`. When `μ N² → 0`, the rescaled waiting time `μ τ_m` converges in distribution to the
gamma law with shape `m - 1` and rate `1`
(`tendstoInDistribution_waitingTime_sequentialFixation`).

## References

* J. Schweinsberg, "The waiting time for m mutations", Electron. J. Probab. 13 (2008),
  paper no. 52, 1442–1478, <https://doi.org/10.1214/EJP.v13-540>, Theorem 2, part 1.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.SequentialFixationWaitingTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.SuccessiveNeutralMutationMoranWanted

open scoped ENNReal

/-- **Sequential fixation limit of the waiting time for `m` mutations.** Fix `m ≥ 2`. For each
population size `N`, let the `m` mutation rates all equal `μ N > 0`, and let `P N` be a law of
the Moran model with successive neutral mutations with these rates (`IsMoranLaw`, which makes
`P N` a probability measure). Assume `μ N * N² → 0` as `N → ∞`. Let `Z` have the gamma law
`gammaMeasure (m - 1) 1` (shape `m - 1`, rate `1`) under a probability measure `P'`. Then the
rescaled waiting times `μ N * τ_m`, with `τ_m = waitingTime N m` taken in `[0, ∞]`, converge
in distribution under `P N` to `Z` (seen in `[0, ∞]`); in particular each of them is
a.e. measurable.

Source: J. Schweinsberg, "The waiting time for m mutations", Electron. J. Probab. 13 (2008),
paper no. 52, 1442–1478, <https://doi.org/10.1214/EJP.v13-540>, Theorem 2, part 1
(`μ ≪ N^{-2}`). -/
theorem_wanted tendstoInDistribution_waitingTime_sequentialFixation {m : ℕ} (hm : 2 ≤ m)
    {μ : ℕ → ℝ} (hμ : ∀ N, 0 < μ N)
    (hlim : Tendsto (fun N : ℕ => μ N * (N : ℝ) ^ 2) atTop (𝓝 0))
    (P : ∀ N, Measure (Trajectory N m)) [∀ N, IsProbabilityMeasure (P N)]
    (hP : ∀ N, IsMoranLaw N m (fun _ => μ N) (P N))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gammaMeasure ((m : ℝ) - 1) 1) P') :
    TendstoInDistribution (fun N p => ENNReal.ofReal (μ N) * waitingTime N m p) atTop
      (fun ω => ENNReal.ofReal (Z ω)) P P'

end WantedExt.Biology.PopulationGenetics.SequentialFixationWaitingTimeWanted
