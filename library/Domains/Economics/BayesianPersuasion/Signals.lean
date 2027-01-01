/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Bayesian persuasion with signals

A Sender chooses what a Receiver learns about a state before the Receiver acts. In the model of
Kamenica and Gentzkow there are finitely many states with a common prior that gives each of them
positive probability, the actions form a compact metric space with at least two points, both
utilities are continuous in the action for each state, and every action is a best response of the
Receiver to some belief. The Sender commits to a signal; the Receiver observes its realization,
updates the prior by Bayes' rule and takes a best response, chosen in the Sender's favor among the
best responses.

This module defines beliefs, best responses, signals and their posteriors, distributions of
posteriors, Bayes plausibility and the concave closure, bundles them with their defining properties
in `BayesianPersuasionWithSignals`, and constructs the model:

* `exists_aHat`: for finitely many states, a compact nonempty space of actions and utilities
  continuous in the action, every belief has a best response that maximizes the Sender's expected
  utility among the best responses.
* `bayesianPersuasionWithSignals`: the model under all these hypotheses, with the best responses of
  `exists_aHat`, the Bayes posteriors (uniform at realizations of probability zero) and every other
  notion given by its definition.

The declarations keep the names under which the model was first stated.
-/

@[expose] public noncomputable section

namespace WantedExt.Economics.BayesianPersuasionWithSignalsWanted

/-- **Beliefs.** For a finite set of states $\Omega$, a belief is a point $\mu$ of the standard
simplex: weights $\mu(\omega) \ge 0$ that sum to $1$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
abbrev Belief (Ω : Type*) := Convexity.StdSimplex ℝ Ω

/-- **Expected utility of an action under a belief.** For a utility $u(a, \omega)$, a belief $\mu$
and an action $a$, the sum $\sum_\omega u(a, \omega)\, \mu(\omega)$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def expectedUtility (Ω A : Type*) [Fintype Ω] (u : A → Ω → ℝ)
    (μ : Belief Ω) (a : A) : ℝ :=
  ∑ ω, u a ω * μ.weights ω

/-- **Best responses.** For a utility $u$ and a belief $\mu$, the set $a^*(\mu)$ of the actions $a$
with $\sum_\omega u(b, \omega) \mu(\omega) \le \sum_\omega u(a, \omega) \mu(\omega)$ for every
action $b$. Without further hypotheses it may be empty.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def bestResponses (Ω A : Type*) [Fintype Ω] (u : A → Ω → ℝ)
    (μ : Belief Ω) : Set A :=
  {a | ∀ b, expectedUtility Ω A u μ b ≤ expectedUtility Ω A u μ a}

/-- **Signals.** A signal has a finite set of realizations, represented by $\{0, \dots, n - 1\}$,
and for each state $\omega$ a probability law $\pi(\cdot \mid \omega)$ on the realizations.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
structure Signal (Ω : Type*) where
  /-- The number of realizations. -/
  n : ℕ
  /-- The law of the realization in each state. -/
  law : Ω → Convexity.StdSimplex ℝ (Fin n)

/-- **Probability of a realization.** For a prior $\mu_0$ and a signal $\pi$, the probability
$q(s) = \sum_\omega \pi(s \mid \omega) \mu_0(\omega)$ of the realization $s$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def signalProbability (Ω : Type*) [Fintype Ω] (μ₀ : Belief Ω)
    (π : Signal Ω) (s : Fin π.n) : ℝ :=
  ∑ ω, (π.law ω).weights s * μ₀.weights ω

/-- **Distributions of posteriors.** A probability mass function on beliefs with finite support.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
abbrev PosteriorDistribution (Ω : Type*) :=
  {τ : PMF (Belief Ω) // τ.support.Finite}

/-- **The mass of a belief.** The probability $\tau(\mu)$ of the belief $\mu$ under a distribution
of posteriors $\tau$, as a real number.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def posteriorMass (Ω : Type*) (τ : PosteriorDistribution Ω) (μ : Belief Ω) : ℝ :=
  (τ.val μ).toReal

/-- **Distributions of posteriors as measures.** The Borel probability measure on beliefs associated
with a distribution of posteriors.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def posteriorMeasure (Ω : Type*) (τ : PosteriorDistribution Ω) :
    @MeasureTheory.ProbabilityMeasure (Belief Ω) (borel (Belief Ω)) := by
  letI : MeasurableSpace (Belief Ω) := borel (Belief Ω)
  exact ⟨τ.val.toMeasure, inferInstance⟩

/-- **The mean of a distribution of posteriors.** For a distribution of posteriors $\tau$ and a
state $\omega$, the weight $\sum_\mu \tau(\mu)\, \mu(\omega)$ of $\omega$ under the mean belief, the
sum running over the finite support of $\tau$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
def meanPosterior (Ω : Type*) (τ : PosteriorDistribution Ω) (ω : Ω) : ℝ := by
  classical
  exact τ.property.toFinset.sum (fun μ => posteriorMass Ω τ μ * μ.weights ω)

open Classical in
/-- **The model of Bayesian persuasion with signals.** For a finite set of states, a type of
actions, a prior $\mu_0$, a Receiver's utility $u$ and a Sender's utility $v$, the data of the model
with their defining properties: a best response $\hat a(\mu)$ to every belief that is best for the
Sender among the best responses, and the Sender's expected utility $\hat v(\mu)$ there; the
posterior after each realization of each signal, given by Bayes' rule when the realization has
positive probability; the value and the gain of each signal; benefit from persuasion; optimal and
straightforward signals; the distributions of posteriors that a signal induces and the beliefs it
induces; Bayes plausibility; and the concave closure of $\hat v$.

Source: in substance, E. Kamenica and M. Gentzkow, Bayesian persuasion, American Economic Review 101
(2011). -/
structure BayesianPersuasionWithSignals (Ω A : Type*) [Fintype Ω]
    (μ₀ : Belief Ω) (u v : A → Ω → ℝ) where
  /-- The action $\hat a(\mu)$ that the Receiver takes at the belief $\mu$. -/
  aHat : Belief Ω → A
  aHat_mem : ∀ μ, aHat μ ∈ bestResponses Ω A u μ
  aHat_max : ∀ μ a, a ∈ bestResponses Ω A u μ →
    expectedUtility Ω A v μ a ≤ expectedUtility Ω A v μ (aHat μ)
  /-- The Sender's expected utility $\hat v(\mu)$ at the belief $\mu$. -/
  hatV : Belief Ω → ℝ
  hatV_eq : ∀ μ, hatV μ = expectedUtility Ω A v μ (aHat μ)
  /-- The posterior $\mu_s$ after the realization $s$ of a signal. -/
  posterior : (π : Signal Ω) → Fin π.n → Belief Ω
  posterior_eq : ∀ π s, 0 < signalProbability Ω μ₀ π s → ∀ ω,
    (posterior π s).weights ω =
      (π.law ω).weights s * μ₀.weights ω / signalProbability Ω μ₀ π s
  /-- The value of a signal, the Sender's expected utility. -/
  value : Signal Ω → ℝ
  value_eq : ∀ π, value π =
    ∑ s, ∑ ω, (π.law ω).weights s * μ₀.weights ω * v (aHat (posterior π s)) ω
  /-- The gain of a signal, its value minus $\hat v(\mu_0)$. -/
  gain : Signal Ω → ℝ
  gain_eq : ∀ π, gain π = value π - hatV μ₀
  /-- The Sender benefits from persuasion: some signal has positive gain. -/
  BenefitsFromPersuasion : Prop
  benefits_iff : BenefitsFromPersuasion ↔ ∃ π, 0 < gain π
  /-- A signal is optimal: no signal has a higher value. -/
  IsOptimal : Signal Ω → Prop
  optimal_iff : ∀ π, IsOptimal π ↔ ∀ π', value π' ≤ value π
  /-- A signal is straightforward: an injective labelling of its realizations by actions gives the
  Receiver's action at every realization of positive probability. -/
  IsStraightforward : Signal Ω → Prop
  straightforward_iff : ∀ π, IsStraightforward π ↔
    ∃ label : Fin π.n ↪ A, ∀ s, 0 < signalProbability Ω μ₀ π s →
      aHat (posterior π s) = label s
  /-- A signal induces a distribution of posteriors. -/
  Induces : Signal Ω → PosteriorDistribution Ω → Prop
  induces_iff : ∀ π τ, Induces π τ ↔
    (τ.val.support = {μ | ∃ s, 0 < signalProbability Ω μ₀ π s ∧ posterior π s = μ}) ∧
      ∀ μ, posteriorMass Ω τ μ =
        ∑ s, if posterior π s = μ then signalProbability Ω μ₀ π s else 0
  /-- A belief is induced by a signal. -/
  IsInduced : Signal Ω → Belief Ω → Prop
  induced_iff : ∀ π μ, IsInduced π μ ↔
    ∃ τ, Induces π τ ∧ 0 < posteriorMass Ω τ μ
  /-- A distribution of posteriors is Bayes plausible: its mean is the prior. -/
  IsBayesPlausible : PosteriorDistribution Ω → Prop
  bayesPlausible_iff : ∀ τ, IsBayesPlausible τ ↔ ∀ ω, meanPosterior Ω τ ω = μ₀.weights ω
  /-- The concave closure $V$ of $\hat v$: the supremum of the reals $z$ such that $(\mu, z)$ lies
  in the convex hull of the graph of $\hat v$, read as $0$ when they are not bounded above. -/
  concaveClosure : Belief Ω → ℝ
  concaveClosure_eq : ∀ μ, concaveClosure μ =
    sSup {z : ℝ | ((fun ω => μ.weights ω), z) ∈
      convexHull ℝ (Set.range (fun ν : Belief Ω => ((fun ω => ν.weights ω), hatV ν)))}


-- The expected utility of a belief is continuous in the action.
private theorem continuous_expectedUtility {Ω A : Type*} [Fintype Ω] [TopologicalSpace A]
    {u : A → Ω → ℝ} (hu : ∀ ω, Continuous (fun a => u a ω)) (μ : Belief Ω) :
    Continuous (expectedUtility Ω A u μ) := by
  unfold expectedUtility
  fun_prop

-- The best responses to a belief form a closed set.
private theorem isClosed_bestResponses {Ω A : Type*} [Fintype Ω] [TopologicalSpace A]
    {u : A → Ω → ℝ} (hu : ∀ ω, Continuous (fun a => u a ω)) (μ : Belief Ω) :
    IsClosed (bestResponses Ω A u μ) := by
  have : bestResponses Ω A u μ =
      ⋂ b, {a | expectedUtility Ω A u μ b ≤ expectedUtility Ω A u μ a} := by
    ext a
    simp [bestResponses]
  rw [this]
  exact isClosed_iInter fun b =>
    isClosed_le continuous_const (continuous_expectedUtility hu μ)

/-- **For finitely many states, a compact nonempty space of actions and utilities continuous in the
action for each state, every belief has a best response that maximizes the Sender's expected utility
among the best responses.** The best responses to a belief form a nonempty closed set, on which the
Sender's expected utility attains its maximum.

Source: derived here. -/
theorem exists_aHat {Ω A : Type*} [Fintype Ω] [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] {u v : A → Ω → ℝ} (hu : ∀ ω, Continuous (fun a => u a ω))
    (hv : ∀ ω, Continuous (fun a => v a ω)) (μ : Belief Ω) :
    ∃ a ∈ bestResponses Ω A u μ, ∀ b ∈ bestResponses Ω A u μ,
      expectedUtility Ω A v μ b ≤ expectedUtility Ω A v μ a := by
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_expectedUtility hu μ).continuousOn
  have hne : (bestResponses Ω A u μ).Nonempty := ⟨a₀, fun b => ha₀ (Set.mem_univ b)⟩
  obtain ⟨a, ha, hmax⟩ := ((isClosed_bestResponses hu μ).isCompact).exists_isMaxOn hne
    (continuous_expectedUtility hv μ).continuousOn
  exact ⟨a, ha, fun b hb => hmax hb⟩

-- The construction uses neither the positivity of the prior nor the hypothesis that every action
-- is a best response to some belief: both belong to the model, so they stay in the signature.
set_option linter.unusedVariables false in
open Classical in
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
def bayesianPersuasionWithSignals (Ω A : Type*) [Fintype Ω] [Nonempty Ω]
    [MetricSpace A] [CompactSpace A] [Nontrivial A]
    (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (u v : A → Ω → ℝ)
    (hu : ∀ ω, Continuous (fun a => u a ω))
    (hv : ∀ ω, Continuous (fun a => v a ω))
    (hActions : ∀ a, ∃ μ : Belief Ω, a ∈ bestResponses Ω A u μ) :
    BayesianPersuasionWithSignals Ω A μ₀ u v :=
  let aHat : Belief Ω → A := fun μ => (exists_aHat hu hv μ).choose
  let posterior : (π : Signal Ω) → Fin π.n → Belief Ω := fun π s =>
    Convexity.StdSimplex.normalize (fun ω => (π.law ω).weights s * μ₀.weights ω)
      (fun ω => mul_nonneg ((π.law ω).nonneg s) (μ₀.nonneg ω))
  let value : Signal Ω → ℝ := fun π =>
    ∑ s, ∑ ω, (π.law ω).weights s * μ₀.weights ω * v (aHat (posterior π s)) ω
  { aHat := aHat
    aHat_mem := fun μ => (exists_aHat hu hv μ).choose_spec.1
    aHat_max := fun μ a ha => (exists_aHat hu hv μ).choose_spec.2 a ha
    hatV := fun μ => expectedUtility Ω A v μ (aHat μ)
    hatV_eq := fun _ => rfl
    posterior := posterior
    posterior_eq := fun π s hs ω => by
      simp only [posterior]
      rw [Convexity.StdSimplex.normalize_weights,
        Convexity.StdSimplex.normalizeWeights_of_pos hs]
      rfl
    value := value
    value_eq := fun _ => rfl
    gain := fun π => value π - expectedUtility Ω A v μ₀ (aHat μ₀)
    gain_eq := fun _ => rfl
    BenefitsFromPersuasion := _
    benefits_iff := Iff.rfl
    IsOptimal := _
    optimal_iff := fun _ => Iff.rfl
    IsStraightforward := _
    straightforward_iff := fun _ => Iff.rfl
    Induces := _
    induces_iff := fun _ _ => Iff.rfl
    IsInduced := _
    induced_iff := fun _ _ => Iff.rfl
    IsBayesPlausible := _
    bayesPlausible_iff := fun _ => Iff.rfl
    concaveClosure := _
    concaveClosure_eq := fun _ => rfl }

end WantedExt.Economics.BayesianPersuasionWithSignalsWanted
