/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Extinction
public import Domains.Biology.CyclicDiffusionCriterion.Mixing

/-!
# Stochastic rock–paper–scissors persistence criterion

The log-face estimates give accessibility and local overlap. Uniform occupation estimates
then give a boundary obstruction to stationarity. The balanced invasion score separates the
two signs of the criterion. In the positive case a common weak occupation limit of full
interior mass also gives convergence of the transition laws in total variation.
-/

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Stochastic rock–paper–scissors persistence criterion.** Under Assumptions 2.1–2.2,
a type (a) system is strongly stochastically persistent when the sum of invasion products
is positive: it has exactly one interior invariant probability, almost-sure weak convergence
of occupation measures, and convergence of transition laws in total variation from every
interior initial state. If the sum is negative, almost surely all weak occupation limit
points are convex combinations of the three axis measures and the least abundant species
has strictly negative upper exponential growth rate. No conclusion is asserted at zero.

The SDE (covariance `ΓᵀΓ`) enters through its martingale problem on continuous paths; this
declaration does not prove that this martingale problem determines the law of the strong solution;
its Markov, face-preserving and Feller properties are supplied by source Lemma 3.1. The axis-rate
integrability and resident zero rates in the type (a) hypothesis are supplied by the source's
standing assumptions and Proposition 3.1.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems" (2020), Sections 2–3, Theorem 3.1,
and Section 6, Lemma 6.1 and proof, https://doi.org/10.48550/arXiv.2004.00535. -/
public theorem persistence_criterion (d : KolmogorovData) (P : Kernel State Trajectory)
    (μ : Fin 3 → ProbabilityMeasure State) (hstanding : StandingAssumptions d)
    (hdiffusion : IsKolmogorovDiffusion d P) (htype : IsRockPaperScissorsTypeA d P μ) :
    (0 < dichotomyProd d μ → ∃ π : ProbabilityMeasure State,
      IsInvariant P π ∧ (π : Measure State) interiorStates = 1 ∧
      (∀ ν : ProbabilityMeasure State,
        IsInvariant P ν → (ν : Measure State) interiorStates = 1 → ν = π) ∧
      ∀ y ∈ interiorStates,
        (∀ᵐ ω ∂P y, Tendsto (occupationMeasure ω) atTop (𝓝 π)) ∧
        Tendsto (fun t => etvDist (transition P t y) (π : Measure State)) atTop (𝓝 0)) ∧
    (dichotomyProd d μ < 0 → ∀ y ∈ interiorStates, ∀ᵐ ω ∂P y,
      (∀ ν : ProbabilityMeasure State,
        MapClusterPt ν atTop (occupationMeasure ω) → InAxisConvexHull μ ν) ∧
      rareSpeciesRate ω < 0) := by
  refine ⟨?_, negative hstanding hdiffusion htype⟩
  intro hs
  obtain ⟨π, hi, hπ, hu, hw⟩ := positive hstanding hdiffusion htype hs
  exact ⟨π, hi, hπ, hu, fun y hy =>
    ⟨hw y hy, mixing hstanding hdiffusion hi hπ hw hy⟩⟩

end WantedExt.Biology.StochasticRockPaperScissorsWanted
