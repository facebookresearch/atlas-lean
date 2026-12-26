/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CyclicDiffusionCriterion.Model
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The species support of `μ`: the species whose coordinate is positive with `μ`-probability
one. This definition accepts every probability measure; for an ergodic invariant measure it is the
set `I_μ` of the source.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.2, https://doi.org/10.1214/21-AAP1699. -/
noncomputable def speciesSupport (μ : ProbabilityMeasure State) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i => (μ : Measure State) {x | 0 < x i} = 1

/-- The rock–paper–scissors sign patterns for three species. There are ergodic measures `μ i`
concentrated on the three coordinate axes, every species has positive corrected growth at the
origin, and either
`λ₀(μ₁), λ₁(μ₂), λ₂(μ₀) > 0 > λ₀(μ₂), λ₁(μ₀), λ₂(μ₁)` or all six inequalities
are reversed.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.6, https://doi.org/10.1214/21-AAP1699. -/
def IsRockPaperScissors (d : KolmogorovData) (P : Kernel State Trajectory) : Prop :=
  ∃ μ : Fin 3 → ProbabilityMeasure State,
    (∀ i, IsErgodic P (μ i)) ∧
    (∀ i, (μ i : Measure State) (speciesAxis i) = 1) ∧
    (∀ i, 0 < correctedGrowth d i 0) ∧
    ((0 < invasionRate d (μ 1) 0 ∧ 0 < invasionRate d (μ 2) 1 ∧
        0 < invasionRate d (μ 0) 2 ∧ invasionRate d (μ 2) 0 < 0 ∧
        invasionRate d (μ 0) 1 < 0 ∧ invasionRate d (μ 1) 2 < 0) ∨
      (invasionRate d (μ 1) 0 < 0 ∧ invasionRate d (μ 2) 1 < 0 ∧
        invasionRate d (μ 0) 2 < 0 ∧ 0 < invasionRate d (μ 2) 0 ∧
        0 < invasionRate d (μ 0) 1 ∧ 0 < invasionRate d (μ 1) 2))

/-- Every invasion rate of a species outside the support of an ergodic invariant probability
measure is nonzero.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Assumption 3.1, https://doi.org/10.1214/21-AAP1699. -/
def ExternalRatesNonzero (d : KolmogorovData) (P : Kernel State Trajectory) : Prop :=
  ∀ μ : ProbabilityMeasure State, IsErgodic P μ →
    ∀ i, i ∉ speciesSupport μ → invasionRate d μ i ≠ 0

/-- Every ergodic invariant probability measure whose species support has cardinality at most two
has some strictly positive invasion rate.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Theorem 3.2, https://doi.org/10.1214/21-AAP1699. -/
def BoundaryInvasionCondition (d : KolmogorovData) (P : Kernel State Trajectory) : Prop :=
  ∀ μ : ProbabilityMeasure State, IsErgodic P μ → (speciesSupport μ).card ≤ 2 →
    ∃ i, 0 < invasionRate d μ i

/-- An invariant probability concentrated on the interior that is the unique interior invariant
probability and to which the occupation measures converge weakly almost surely from every
interior initial state.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definitions 3.3–3.4, https://doi.org/10.1214/21-AAP1699. -/
def IsPersistentInvariant (P : Kernel State Trajectory) (π : ProbabilityMeasure State) : Prop :=
  IsInvariant P π ∧ (π : Measure State) interiorStates = 1 ∧
    (∀ ν : ProbabilityMeasure State,
      IsInvariant P ν → (ν : Measure State) interiorStates = 1 → ν = π) ∧
    ∀ y ∈ interiorStates, ∀ᵐ ω ∂P y, Tendsto (occupationMeasure ω) atTop (𝓝 π)

/-- Strong stochastic persistence: there exists an interior invariant probability that is unique
among interior invariant probabilities and attracts occupation measures weakly almost surely from
every interior initial state.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.4, https://doi.org/10.1214/21-AAP1699. -/
def StronglyStochasticallyPersistent (P : Kernel State Trajectory) : Prop :=
  ∃ π : ProbabilityMeasure State, IsPersistentInvariant P π

/-- The event that the occupation measures of `ω` converge weakly to `μ` and, for every species
outside the support of `μ`, its invasion rate is negative and its logarithmic population divided
by time converges to that exact rate. The definition accepts every probability measure `μ`.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.3 and Remark 3.6, https://doi.org/10.1214/21-AAP1699. -/
def BoundaryOutcome (d : KolmogorovData) (μ : ProbabilityMeasure State)
    (ω : Trajectory) : Prop :=
  Tendsto (occupationMeasure ω) atTop (𝓝 μ) ∧
    ∀ i, i ∉ speciesSupport μ → invasionRate d μ i < 0 ∧
      Tendsto (fun t : ℝ≥0 => Real.log (ω t i : ℝ) / (t : ℝ)) atTop
        (𝓝 (invasionRate d μ i))

/-- The probability from initial state `y` of the event `BoundaryOutcome d μ`: weak convergence
of the occupation measures to `μ` and exact exponential decay of every species outside its
support.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.3 and Remark 3.6, https://doi.org/10.1214/21-AAP1699. -/
noncomputable def boundaryOutcomeProbability (d : KolmogorovData)
    (P : Kernel State Trajectory) (y : State) (μ : ProbabilityMeasure State) : ℝ≥0∞ :=
  P y {ω | BoundaryOutcome d μ ω}

/-- There are between one and three ergodic boundary probabilities whose species supports are
pairwise incomparable and have cardinality at most two. From every interior initial state, each
corresponding boundary outcome has positive probability and the probabilities sum to one.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Theorem 3.3 and Remark 3.6, https://doi.org/10.1214/21-AAP1699. -/
def HasBoundaryDecomposition (d : KolmogorovData) (P : Kernel State Trajectory) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ 3 ∧ ∃ μ : Fin k → ProbabilityMeasure State,
    (∀ l, IsErgodic P (μ l)) ∧
    (∀ l, (speciesSupport (μ l)).card ≤ 2) ∧
    (∀ l m, l ≠ m → ¬ (speciesSupport (μ l) ⊆ speciesSupport (μ m))) ∧
    ∀ y ∈ interiorStates,
      (∀ l, 0 < boundaryOutcomeProbability d P y (μ l)) ∧
      ∑ l, boundaryOutcomeProbability d P y (μ l) = 1

/-- The data `d'` change only the per-capita drifts of `d`, uniformly by at most `δ`: the
environmental noise amplitudes `g` and covariance factor `Γ` are unchanged. This specializes the
source's perturbations to the drift-only perturbations produced by its Theorem 3.4; the requirement
that `d'` satisfy Assumptions 2.1–2.2 belongs to `persistence_exclusion_dichotomy`, not this
predicate.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
Definition 3.7 and Theorem 3.4, https://doi.org/10.1214/21-AAP1699. -/
def IsDriftPerturbation (d d' : KolmogorovData) (δ : ℝ) : Prop :=
  d'.g = d.g ∧ d'.Γ = d.Γ ∧ ∀ i x, |d'.f i x - d.f i x| ≤ δ

/-- **Persistence–exclusion dichotomy for three-species stochastic Kolmogorov systems.**
Let `d` satisfy the standing local-Lipschitz, nondegeneracy, dissipativity and noise-growth
assumptions. Let `P` be a Markov kernel of continuous-path laws that start at their input states,
solve the Kolmogorov martingale problem, satisfy the Markov property, preserve coordinate faces
and have Feller transition kernels.

If the system is not rock–paper–scissors and every external invasion rate is nonzero, then all
three conclusions hold: strong stochastic persistence is equivalent to every ergodic boundary
community having a positive invasion rate; every persistent invariant probability attracts the
transition laws in total variation from every interior state; and failure of strong persistence
gives a decomposition into at most three boundary outcomes.

Without requiring the non-rock–paper–scissors or nonzero-rate hypotheses, for every `δ > 0` there
are drift-perturbed data `d'` and a kernel `P'` such that the noise is unchanged, the drift changes
uniformly by at most `δ`, `d'` satisfies the standing assumptions, `P'` has all the diffusion
properties just listed, and every external invasion rate of the perturbed system is nonzero.

Source: A. Hening, D. H. Nguyen, S. J. Schreiber, "A classification of the dynamics of
three-dimensional stochastic ecological systems", *Annals of Applied Probability* 32 (2022),
893–931, Assumptions 2.1–2.2 and 3.1, Definitions 3.2–3.7, Theorems 3.2–3.4 and Remark 3.6,
https://doi.org/10.1214/21-AAP1699. -/
public theorem_wanted persistence_exclusion_dichotomy (d : KolmogorovData)
    (P : Kernel State Trajectory) :
    StandingAssumptions d → IsKolmogorovDiffusion d P →
    ((¬ IsRockPaperScissors d P) → ExternalRatesNonzero d P →
      (StronglyStochasticallyPersistent P ↔ BoundaryInvasionCondition d P) ∧
      (∀ π : ProbabilityMeasure State, IsPersistentInvariant P π →
        ∀ y ∈ interiorStates,
          Tendsto (fun t => etvDist (transition P t y) (π : Measure State)) atTop (𝓝 0)) ∧
      (¬ StronglyStochasticallyPersistent P → HasBoundaryDecomposition d P)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ (d' : KolmogorovData) (P' : Kernel State Trajectory),
      IsDriftPerturbation d d' δ ∧ StandingAssumptions d' ∧
        IsKolmogorovDiffusion d' P' ∧ ExternalRatesNonzero d' P'

end WantedExt.Biology.StochasticRockPaperScissorsWanted
