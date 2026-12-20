/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public noncomputable section

namespace WantedExt.Economics.BayesianPersuasionWithSignalsWanted

abbrev Belief (Ω : Type*) := Convexity.StdSimplex ℝ Ω

def expectedUtility (Ω A : Type*) [Fintype Ω] (u : A → Ω → ℝ)
    (μ : Belief Ω) (a : A) : ℝ :=
  ∑ ω, u a ω * μ.weights ω

def bestResponses (Ω A : Type*) [Fintype Ω] (u : A → Ω → ℝ)
    (μ : Belief Ω) : Set A :=
  {a | ∀ b, expectedUtility Ω A u μ b ≤ expectedUtility Ω A u μ a}

structure Signal (Ω : Type*) where
  n : ℕ
  law : Ω → Convexity.StdSimplex ℝ (Fin n)

def signalProbability (Ω : Type*) [Fintype Ω] (μ₀ : Belief Ω)
    (π : Signal Ω) (s : Fin π.n) : ℝ :=
  ∑ ω, (π.law ω).weights s * μ₀.weights ω

abbrev PosteriorDistribution (Ω : Type*) :=
  {τ : PMF (Belief Ω) // τ.support.Finite}

def posteriorMass (Ω : Type*) (τ : PosteriorDistribution Ω) (μ : Belief Ω) : ℝ :=
  (τ.val μ).toReal

def posteriorMeasure (Ω : Type*) (τ : PosteriorDistribution Ω) :
    @MeasureTheory.ProbabilityMeasure (Belief Ω) (borel (Belief Ω)) := by
  letI : MeasurableSpace (Belief Ω) := borel (Belief Ω)
  exact ⟨τ.val.toMeasure, inferInstance⟩

def meanPosterior (Ω : Type*) (τ : PosteriorDistribution Ω) (ω : Ω) : ℝ := by
  classical
  exact τ.property.toFinset.sum (fun μ => posteriorMass Ω τ μ * μ.weights ω)

open Classical in
structure BayesianPersuasionWithSignals (Ω A : Type*) [Fintype Ω]
    (μ₀ : Belief Ω) (u v : A → Ω → ℝ) where
  aHat : Belief Ω → A
  aHat_mem : ∀ μ, aHat μ ∈ bestResponses Ω A u μ
  aHat_max : ∀ μ a, a ∈ bestResponses Ω A u μ →
    expectedUtility Ω A v μ a ≤ expectedUtility Ω A v μ (aHat μ)
  hatV : Belief Ω → ℝ
  hatV_eq : ∀ μ, hatV μ = expectedUtility Ω A v μ (aHat μ)
  posterior : (π : Signal Ω) → Fin π.n → Belief Ω
  posterior_eq : ∀ π s, 0 < signalProbability Ω μ₀ π s → ∀ ω,
    (posterior π s).weights ω =
      (π.law ω).weights s * μ₀.weights ω / signalProbability Ω μ₀ π s
  value : Signal Ω → ℝ
  value_eq : ∀ π, value π =
    ∑ s, ∑ ω, (π.law ω).weights s * μ₀.weights ω * v (aHat (posterior π s)) ω
  gain : Signal Ω → ℝ
  gain_eq : ∀ π, gain π = value π - hatV μ₀
  BenefitsFromPersuasion : Prop
  benefits_iff : BenefitsFromPersuasion ↔ ∃ π, 0 < gain π
  IsOptimal : Signal Ω → Prop
  optimal_iff : ∀ π, IsOptimal π ↔ ∀ π', value π' ≤ value π
  IsStraightforward : Signal Ω → Prop
  straightforward_iff : ∀ π, IsStraightforward π ↔
    ∃ label : Fin π.n ↪ A, ∀ s, 0 < signalProbability Ω μ₀ π s →
      aHat (posterior π s) = label s
  Induces : Signal Ω → PosteriorDistribution Ω → Prop
  induces_iff : ∀ π τ, Induces π τ ↔
    (τ.val.support = {μ | ∃ s, 0 < signalProbability Ω μ₀ π s ∧ posterior π s = μ}) ∧
      ∀ μ, posteriorMass Ω τ μ =
        ∑ s, if posterior π s = μ then signalProbability Ω μ₀ π s else 0
  IsInduced : Signal Ω → Belief Ω → Prop
  induced_iff : ∀ π μ, IsInduced π μ ↔
    ∃ τ, Induces π τ ∧ 0 < posteriorMass Ω τ μ
  IsBayesPlausible : PosteriorDistribution Ω → Prop
  bayesPlausible_iff : ∀ τ, IsBayesPlausible τ ↔ ∀ ω, meanPosterior Ω τ ω = μ₀.weights ω
  concaveClosure : Belief Ω → ℝ
  concaveClosure_eq : ∀ μ, concaveClosure μ =
    sSup {z : ℝ | ((fun ω => μ.weights ω), z) ∈
      convexHull ℝ (Set.range (fun ν : Belief Ω => ((fun ω => ν.weights ω), hatV ν)))}

/-- **Bayesian persuasion with signals.** For a nonempty finite state space `Ω`,
a compact metric action space `A` with at least two elements, a common prior
`μ₀` satisfying `μ₀(ω) > 0` for every state, and utilities continuous in the
action for each state, `a*(μ) = {a | ∀ b, ∑ω u(b,ω) μ(ω) ≤ ∑ω u(a,ω) μ(ω)}`.
Every action belongs to `a*(μ)` for some belief. The object specifies a choice
`â(μ) ∈ a*(μ)` maximizing `∑ω v(a,ω) μ(ω)` on that set, and
`v̂(μ) = ∑ω v(â(μ),ω) μ(ω)`.

A signal has a finite realization space, represented up to relabeling by `Fin n`,
and a probability law `π(·|ω)` for each state. With
`q(s) = ∑ω π(s|ω) μ₀(ω)`, its posterior is
`μ_s(ω) = π(s|ω) μ₀(ω) / q(s)` when `q(s) > 0`; at null realizations it is an
arbitrary belief. The Receiver observes the signal and its realization and plays
`â(μ_s)`. The signal value is `∑s ∑ω π(s|ω) μ₀(ω) v(â(μ_s),ω)`, its gain is
its value minus `v̂(μ₀)`, benefit means some signal has positive gain, and
optimality means no signal has higher value. Straightforwardness means there is
an injective labeling of realizations by actions, with `â(μ_s)` equal to the label
at every positive-probability realization.

A posterior distribution is a finite-support probability mass function `τ`,
interpreted as its associated Borel probability measure. A signal induces it
when its support is exactly the positive-probability posteriors and
`τ(μ) = ∑{s : μ_s = μ} q(s)`. A belief is induced by a signal when an induced
posterior distribution assigns it positive mass. Bayes plausibility means
`∑μ τ(μ) μ(ω) = μ₀(ω)` for every state. The concave closure is
`V(μ) = sup {z | (μ,z) ∈ convexHull ℝ (graph v̂)}`. Strict positivity of the prior
expresses relative interior of the simplex; null realizations are excluded from
the support and obedience conditions.

Source: E. Kamenica and M. Gentzkow, "Bayesian persuasion", American Economic
Review 101(6) (2011), 2590–2615, https://doi.org/10.1257/aer.101.6.2590,
Sections I.A–I.B (pp. 2593–2596) and footnote 4. -/
def_wanted bayesianPersuasionWithSignals (Ω A : Type*) [Fintype Ω] [Nonempty Ω]
    [MetricSpace A] [CompactSpace A] [Nontrivial A]
    (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (u v : A → Ω → ℝ)
    (hu : ∀ ω, Continuous (fun a => u a ω))
    (hv : ∀ ω, Continuous (fun a => v a ω))
    (hActions : ∀ a, ∃ μ : Belief Ω, a ∈ bestResponses Ω A u μ) :
    BayesianPersuasionWithSignals Ω A μ₀ u v

end WantedExt.Economics.BayesianPersuasionWithSignalsWanted
