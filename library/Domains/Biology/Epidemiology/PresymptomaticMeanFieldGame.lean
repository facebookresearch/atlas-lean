/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
import MathlibExt.Analysis.ODE.ScalarRelaxation
import MathlibExt.Probability.Survival.CoxHazard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Rational agents in an epidemic mean-field game with presymptomatic spread

Each agent of the mean-field games of Olmez et al. has an epidemiological state in
`{s, a, i, r, d}` (susceptible, presymptomatic, symptomatic, recovered, dead) that moves as a
continuous-time Markov chain: `s → a` at rate `η + λ^{SA} β_t U_t`, where `U_t ∈ [0, 1]` is the
agent's activity, `β_t` the average activity of infectious agents and `η ≥ 0` a baseline rate,
then `a → i`, `a → r`, `i → r` and `i → d` at the fixed rates `λ^{AI}`, `λ^{AR}`, `λ^{IR}`,
`λ^{ID}`. The agent minimises the discounted cost
`J = E(∫_0^T e^{-γt} (c^h(X_t) + c^a(X_t) U_t - α_t U_t) dt + e^{-γT} φ(X_T))` up to absorption
in `{r, d}`, where `α_t` rewards activity. Both sources fix the health cost
`c^h(s) = c^h(a) = 0`, `c^h(i) = 1` (their Fig. 1(b)). The first source has `η = 0` and
`λ^{AR} = 0`, and `α_t` the average activity of the population; the second adds the baseline rate
`η` and the transition `a → r` (`λ^{AR}`), and has a constant reward `α`. The general health costs
`c^h(a)` and `c^h(i)` are this module's generalization.

## Encoding

The chain is described by its law. For a control and initial weights summing to `1`, the state
weights `ρ_t(x)` are the marginal of the sources' joint law `ρ_t(x, u)` of `(X_t, U_t)` and the
activity weights are `μ_t(x) = ∫₀¹ u ρ_t(x, u) du`; a feedback law `U_t = u(t, X_t)` has
`μ_t(x) = u(t, x) ρ_t(x)`. The forward equations ((2a)–(2b) of the first source, (6a)–(6b) of
the second) with `0 ≤ μ ≤ ρ` (`IsStateActivityLaw`) are the sources' model of the weights of a
control, taken as such: they are not derived here from a chain built on a probability space. That
the cost `J` of a control is the integral `cost` of its weights is a standard computation from the
sources' `J`, not stated by the sources. In `cost`, the running cost
`c(x, u; α) = c^h(x) + c^a(x) u - α u` is integrated against the weights of `s`, `a` and `i`, and
the terminal cost `e^{-γT} φ(X_T)` against the discounted absorption fluxes
`λ^{AR} ρ_t(a) + λ^{IR} ρ_t(i)` into `r` and `λ^{ID} ρ_t(i)` into `d`, and as `φ(x)` for initial
weight in an absorbing state `x` (`T = 0`). A control enters the law and the cost only through
`μ`, so the optimisation runs over all state–activity laws, Markov or not; the sources'
admissible controls (fully observed: adapted to `σ(X_t)`, that is feedback laws) give the laws
with `μ_t(x) = u(t, x) ρ_t(x)`.
A feedback law is optimal from an initial law, with a value (`IsOptimalFrom`), when its laws
attain the least cost of all state–activity laws from that initial law. The value function
`v_t(x)` (`valueFunction`) is the infimum of the costs of the problem started in `x` at time `t`:
of the costs from the unit weight on `x` under the shifted process `r ↦ β_{t+r}`, both terms of
the cost discounted from `t`. An equilibrium of the infectious activity for a given
reward `α` (`IsEquilibriumForReward`) is the best-response part of the sources' Definition 1,
restricted to feedback laws: `β` is a measurable `[0, 1]`-valued process, `α` is measurable and
bounded, each attribute's feedback law is optimal given `(β, α)` from that attribute's initial
law, and `β` is the `p`-weighted activity of the infectious agents under the population flows of
those laws (1a). It is the second source's equilibrium, whose reward `α` is a given constant. A
mean-field equilibrium (`IsMeanFieldEquilibrium`), the first source's Definition 1, is such an
equilibrium in which `α` is also the `p`-weighted activity of the population (1b), the recovered
counted as active. The existence results also show that the equilibrium feedback laws are
optimal from every initial law.

## Main definitions

* `AgentParams`: the rates, the costs and the discount of an agent.
* `IsStateActivityLaw`: state and activity weights solving the forward equations.
* `cost`: the discounted cost of state and activity weights.
* `IsOptimalFrom`: a feedback law that is optimal from an initial law, with its value.
* `valueFunction`: the value function of the agent's problem started at a time `t`.
* `IsEquilibriumForReward`: an equilibrium of the infectious activity, for a given activity
  reward, of feedback laws over a set of weighted attributes, whose weighted activity is the sum
  of a summable family.
* `IsMeanFieldEquilibrium`: a mean-field equilibrium, in which the reward is also the
  population's activity.

## Main results

* `isolation_threshold_and_equilibrium`: Propositions 1 and 2 of the first source, in its model
  (`η = λ^{AR} = 0`, `c^h(a) = 0`) and under its hypotheses `λ^{SA}, λ^{AI} > 0` and
  `φ̄(i) > 0`. Under a constant mean field `β̄ ≥ 0`, `ᾱ < 1`, infected agents isolate, with values
  `φ̄(a)` and `φ̄(i)`; with `β^crit = ᾱ / (λ^{SA} φ̄(a))`, a susceptible agent is fully active,
  with value `(λ^{SA} β̄ φ̄(a) - ᾱ) / (λ^{SA} β̄ + γ)`, if `β̄ < β^crit`, isolates, with value `0`,
  if `β̄ > β^crit`, and isolating is optimal, with value `0`, at `β̄ = β^crit`; the optimal
  activity is unique almost everywhere when `β̄ ≠ β^crit`, and infected states isolate almost
  everywhere under every optimal law. For any initial distributions of countably many attributes
  with a probability mass function and no baseline infection, isolating infected agents and fully
  active susceptibles form a mean-field equilibrium with `β = 0`, a constant susceptible fraction
  and `α_t = ∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ)) ∈ [0, 1]`.
* `isolation_threshold_kappa` (derived here, not the source's): the same threshold for general
  agent parameters with `η = 0`, as the comparison of `κ = λ^{SA} β φ̄(a)` with `α`, and its
  relation to `β^crit` in each of the three cases when `λ^{SA} φ̄(a) > 0`.
* `cost_eq_zero_at_threshold` (derived here, not stated in the source): for `η = 0` and at
  `κ = α`, every law of a susceptible agent whose infected states isolate almost everywhere has
  the optimal cost `0`, so every activity of a susceptible agent is optimal there.
* `isOptimalFrom_noInfection` (after Proposition 2(1) of the first source): with `β = 0`, `η = 0`
  and a measurable reward in `[0, 1]`, being active when susceptible and isolating when infected
  is optimal from every nonnegative initial law.
* `critical_transmission_level`: Propositions 1, 3 and 6 of the second source, for `α < 1`.
  Under a measurable `β ∈ [0, 1]`, infected agents isolate, with the stationary values `φ̄(a)`
  and `φ̄(i)`, and `v_t(s)` solves the HJB equation
  `-v'_t(s) + (γ + η) v_t(s) = η φ̄(a) + min_{u ∈ [0, 1]} (λ^{SA} β_t (φ̄(a) - v_t(s)) - α) u`,
  in integral form and with a derivative almost everywhere. Under a constant `β̄ ≥ 0`, a
  susceptible agent is fully active, with value
  `((λ^{SA} β̄ + η) φ̄(a) - α) / (λ^{SA} β̄ + γ + η)`, if `λ^{SA} β̄ φ̄(a) γ < α (γ + η)`, and
  isolates, with value `η φ̄(a) / (γ + η)`, otherwise, uniquely almost everywhere except at
  equality; the condition is `β̄ < β̄^crit = α / (λ^{SA} φ̄(a)) (1 + η / γ)` when
  `λ^{SA} φ̄(a) > 0`. For finitely many attributes, every equilibrium for a constant reward
  `α < 1` (`IsEquilibriumForReward`) has `β = 0` almost everywhere, and `β = 0` is one.

## Implementation notes

The proofs use the discounted (Laplace) forms `γ L[ρ(x)] = ρ_0(x) + L[ρ'(x)]` of the forward
equations, where `L[f] = ∫_{(0,∞)} e^{-γt} f(t) dt`, obtained by integrating by parts against
`e^{-γt}` with Mathlib's integration by parts for absolutely continuous functions. For `β`
measurable and bounded on `[0, ∞)` and a constant reward `α`, they turn the cost into
`L[(λ^{SA} φ̄(a) β - α) μ(s)] + η φ̄(a) L[ρ(s)] + (1 - α) L[μ(a) + μ(i)]` plus
`∑_{x ≠ s} φ̄(x) ρ_0(x)`, with `φ̄(r) = φ(r)` and `φ̄(d) = φ(d)`. Under a constant `β ≥ 0` they
bound `L[μ(s)] ≤ ρ_0(s) / (γ + η + λ^{SA} β)`. The laws of stationary feedback laws are
`ρ_t = ρ_0 exp (t Q)` for the chain's generator `Q` (`ProbabilityTheory.ctmcTransition`). For a
time-varying `β`, the solution `w` of the HJB equation is the fixed point of the contraction
`w ↦ (t ↦ ∫_{(t,∞)} e^{-k (r - t)} g_w(r) dr)` on bounded continuous functions, with
`g_w(r) = η φ̄(a) + min 0 (λ^{SA} β_r (φ̄(a) - w_r) - α) + λ^{SA} w_r` and `k = γ + η + λ^{SA}`.
For `β` measurable with values in `[0, 1]` and a constant reward `α ≤ 1`, integrating
`e^{-γt} w_t ρ_t(s)` by parts shows that every law costs at least
`w_0 ρ_0(s) + ∑_{x ≠ s} φ̄(x) ρ_0(x)`, and the feedback law active in `s` exactly when
`λ^{SA} β_t (φ̄(a) - w_t) < α`, whose law is built by variation of constants, attains this
bound; so `v_t(s) = w_t`.

## References

* S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
  "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", 2022 American Control
  Conference (ACC), 3648–3655; arXiv:2111.10422v1: Sections II–III, Definition 1,
  Propositions 1 and 2, Remarks 2–4 and Appendix A.
* S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
  "How does a Rational Agent Act in an Epidemic?", 2022 IEEE 61st Conference on Decision and
  Control (CDC), 5536–5543; arXiv:2206.02222v1: Sections II–V, Table I, Definition 1,
  Propositions 1, 3 and 6 and Appendix A.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset Matrix ProbabilityTheory
open MathlibExt.Biology.Dynamics.FeedForwardLoop
  (relaxation continuous_relaxation relaxation_eq_add_integral)
open scoped Interval BoundedContinuousFunction

namespace Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame

-- The epidemiological states: susceptible, presymptomatic (infectious, without symptoms),
-- symptomatic, recovered and dead.
inductive AgentState
  /-- Susceptible. -/
  | s
  /-- Presymptomatic: infectious, without symptoms. -/
  | a
  /-- Symptomatic. -/
  | i
  /-- Recovered. -/
  | r
  /-- Dead. -/
  | d
  deriving DecidableEq

instance : Fintype AgentState where
  elems := {.s, .a, .i, .r, .d}
  complete x := by cases x <;> simp

/-- **Agent parameters of the presymptomatic-spread epidemic mean-field game.** The infection
rate `λ^{SA}` (`rateSA`) and the baseline infection rate `η` (`baselineRate`), the rates `λ^{AI}`
(`rateAI`) and `λ^{AR}` (`rateAR`) from the infectious state without symptoms to the symptomatic
and the recovered state, the recovery and death rates `λ^{IR}` and `λ^{ID}` (`rateIR`, `rateID`)
of a symptomatic agent, the health cost `c^h` (`healthCost`, used at `a` and `i`), the discount
`γ` (`discount`) and the terminal cost `φ` (`terminalCost`, used at `r` and `d`). The rates are
nonnegative and `γ > 0`. An attribute of the agents, such as age, is modelled by one structure per
attribute.

Source: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
"Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1,
Section II.A and Fig. 1 (the transition graph without `η` and `λ^{AR}`, the costs, the discount
and the terminal cost; the rates on `{a, i, r, d}` depend on the attribute); S. Y. Olmez et al.,
"How does a Rational Agent Act in an Epidemic?", arXiv:2206.02222v1, Section II.A and Fig. 1
(the baseline rate `η` and the transition `a → r`). Not stated in the cited sources, whose
Fig. 1(b) fixes `c^h(a) = 0` and `c^h(i) = 1`: the general health costs `c^h(a)`, `c^h(i)`. -/
structure AgentParams where
  /-- The infection rate `λ^{SA}`: infection happens at rate `η + λ^{SA} β_t U_t`. -/
  rateSA : ℝ
  /-- The baseline infection rate `η`. -/
  baselineRate : ℝ
  /-- The rate `λ^{AI}` from the infectious state without symptoms to the symptomatic state. -/
  rateAI : ℝ
  /-- The rate `λ^{AR}` from the infectious state without symptoms to the recovered state. -/
  rateAR : ℝ
  /-- The recovery rate `λ^{IR}` of a symptomatic agent. -/
  rateIR : ℝ
  /-- The death rate `λ^{ID}` of a symptomatic agent. -/
  rateID : ℝ
  /-- The health cost `c^h`, used at `a` and `i`. -/
  healthCost : AgentState → ℝ
  /-- The discount `γ`. -/
  discount : ℝ
  /-- The terminal cost `φ`, used at `r` and `d`. -/
  terminalCost : AgentState → ℝ
  /-- The infection rate is nonnegative. -/
  rateSA_nonneg : 0 ≤ rateSA
  /-- The baseline infection rate is nonnegative. -/
  baselineRate_nonneg : 0 ≤ baselineRate
  /-- The rate to the symptomatic state is nonnegative. -/
  rateAI_nonneg : 0 ≤ rateAI
  /-- The rate from the state without symptoms to the recovered state is nonnegative. -/
  rateAR_nonneg : 0 ≤ rateAR
  /-- The recovery rate is nonnegative. -/
  rateIR_nonneg : 0 ≤ rateIR
  /-- The death rate is nonnegative. -/
  rateID_nonneg : 0 ≤ rateID
  /-- The discount is positive. -/
  discount_pos : 0 < discount

-- `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})`, the value of an isolated
-- symptomatic agent.
noncomputable def phiBarI (m : AgentParams) : ℝ :=
  (m.healthCost .i + m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) /
    (m.discount + m.rateIR + m.rateID)

-- `φ̄(a) = (c^h(a) + λ^{AI} φ̄(i) + λ^{AR} φ(r)) / (γ + λ^{AI} + λ^{AR})`, the value of an isolated
-- infectious agent without symptoms.
noncomputable def phiBarA (m : AgentParams) : ℝ :=
  (m.healthCost .a + m.rateAI * phiBarI m + m.rateAR * m.terminalCost .r) /
    (m.discount + m.rateAI + m.rateAR)

/-- **State–activity law of an agent in the presymptomatic-spread epidemic mean-field game.**
For agent parameters `m` and an infectious-activity process `β`, the state weights `ρ t x` and
activity weights `μ t x` on the states `x ∈ {s, a, i, r, d}` form a state–activity law when, for
`t ≥ 0`, `0 ≤ μ t x ≤ ρ t x`, each `t ↦ ρ t x` is continuous on `[0, ∞)`, each `t ↦ μ t x` is
measurable, and the forward equations hold in integrated form, with `ν = η ρ(s) + λ^{SA} β μ(s)`:
`ρ_t(s) = ρ_0(s) - ∫₀ᵗ ν`, `ρ_t(a) = ρ_0(a) + ∫₀ᵗ (ν - (λ^{AI} + λ^{AR}) ρ(a))`,
`ρ_t(i) = ρ_0(i) + ∫₀ᵗ (λ^{AI} ρ(a) - (λ^{IR} + λ^{ID}) ρ(i))`,
`ρ_t(r) = ρ_0(r) + ∫₀ᵗ (λ^{AR} ρ(a) + λ^{IR} ρ(i))` and `ρ_t(d) = ρ_0(d) + ∫₀ᵗ λ^{ID} ρ(i)`.
The definition takes any real data, and an interval integral of a non-integrable function is `0`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.B, equations (2a)–(2b) (the case `η = 0`,
`λ^{AR} = 0`), with the transition graph of Fig. 1 and the notation of (1a)–(1b); Olmez et al.,
arXiv:2206.02222v1, Section V, equations (6a)–(6b) and Fig. 1(a). -/
structure IsStateActivityLaw (m : AgentParams) (β : ℝ → ℝ) (ρ μ : ℝ → AgentState → ℝ) :
    Prop where
  /-- Each state weight is continuous on `[0, ∞)`. -/
  continuousOn : ∀ x, ContinuousOn (fun t => ρ t x) (Ici 0)
  /-- Each activity weight is measurable. -/
  measurable : ∀ x, Measurable fun t => μ t x
  /-- The activity weights are nonnegative for `t ≥ 0`. -/
  activity_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ μ t x
  /-- The activity weights are at most the state weights for `t ≥ 0`. -/
  activity_le : ∀ t, 0 ≤ t → ∀ x, μ t x ≤ ρ t x
  /-- The susceptible equation. -/
  s_eq : ∀ t, 0 ≤ t → ρ t .s = ρ 0 .s -
    ∫ τ in (0 : ℝ)..t, (m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s)
  /-- The equation of the infectious state without symptoms. -/
  a_eq : ∀ t, 0 ≤ t → ρ t .a = ρ 0 .a + ∫ τ in (0 : ℝ)..t,
    (m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s - (m.rateAI + m.rateAR) * ρ τ .a)
  /-- The symptomatic equation. -/
  i_eq : ∀ t, 0 ≤ t → ρ t .i =
    ρ 0 .i + ∫ τ in (0 : ℝ)..t, (m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i)
  /-- The recovered equation. -/
  r_eq : ∀ t, 0 ≤ t →
    ρ t .r = ρ 0 .r + ∫ τ in (0 : ℝ)..t, (m.rateAR * ρ τ .a + m.rateIR * ρ τ .i)
  /-- The dead equation. -/
  d_eq : ∀ t, 0 ≤ t → ρ t .d = ρ 0 .d + ∫ τ in (0 : ℝ)..t, m.rateID * ρ τ .i

/-- **Discounted cost of a state–activity law in the presymptomatic-spread mean-field game.**
For agent parameters `m`, an activity-reward process `α` and state and activity weights `ρ`,
`μ`, the cost is `∫_{(0,∞)} e^{-γt} (∑_{x ∈ {s,a,i}} (c^h(x) ρ_t(x) + (c^a(x) - α_t) μ_t(x))`
`+ λ^{AR} φ(r) ρ_t(a) + (λ^{IR} φ(r) + λ^{ID} φ(d)) ρ_t(i)) dt + ρ_0(r) φ(r) + ρ_0(d) φ(d)`, with
the health cost `c^h(s) = 0` and `c^h(a)`, `c^h(i)` from `m`, and the altruistic costs
`c^a(s) = 0`, `c^a(a) = c^a(i) = 1`. The integral over `(0, ∞)` is the Bochner integral, `0` when
the integrand is not integrable.

Source: Olmez et al., arXiv:2111.10422v1, Section II.A and Fig. 1(b), and arXiv:2206.02222v1,
Section II.A and Fig. 1(b) (the cost `J`, the running cost `c`, the cost tables and the stopping
time `T`). Not stated in the cited sources, whose Fig. 1(b) fixes `c^h(a) = 0` and
`c^h(i) = 1`: the general health costs `c^h(a)`, `c^h(i)`. -/
noncomputable def cost (m : AgentParams) (α : ℝ → ℝ) (ρ μ : ℝ → AgentState → ℝ) : ℝ :=
  (∫ t in Ioi 0, Real.exp (-(m.discount * t)) *
      (-α t * μ t .s + (m.healthCost .a * ρ t .a + (1 - α t) * μ t .a) +
        (m.healthCost .i * ρ t .i + (1 - α t) * μ t .i) +
        m.rateAR * m.terminalCost .r * ρ t .a +
        (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) * ρ t .i)) +
    ρ 0 .r * m.terminalCost .r + ρ 0 .d * m.terminalCost .d

/-! ### Analytic helpers -/

-- Discounted integral over `(0, ∞)`.
private noncomputable def disc (γ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(γ * t)) * f t

private theorem integrableOn_disc {γ C : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hb : ∀ t, 0 ≤ t → |f t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0) := by
  have he : IntegrableOn (fun t : ℝ => Real.exp (-(γ * t))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hγ
  refine Integrable.mul_bdd he hf (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa [Real.norm_eq_abs] using hb t (le_of_lt ht)

-- Laplace identity for `h t = C + ∫₀ᵗ g` (`t ≥ 0`), with `g` interval integrable, `e^{-γt} g` and
-- `e^{-γt} h` integrable on `(0, ∞)` and `e^{-γt} h t → 0`: `γ L[h] = C + L[g]`.
private theorem disc_eq_of_integral {γ C : ℝ} {g h : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hgi : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0))
    (hhi : IntegrableOn (fun t => Real.exp (-(γ * t)) * h t) (Ioi 0))
    (hh : ∀ t, 0 ≤ t → h t = C + ∫ τ in (0 : ℝ)..t, g τ)
    (hlim : Tendsto (fun t => Real.exp (-(γ * t)) * h t) atTop (𝓝 0)) :
    γ * disc γ h = C + disc γ g := by
  set F : ℝ → ℝ := fun t => Real.exp (-(γ * t)) with hFdef
  set H : ℝ → ℝ := fun t => C + ∫ τ in (0 : ℝ)..t, g τ with hHdef
  have hFd : ∀ t, HasDerivAt F (-γ * F t) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul γ).neg.exp
    simpa [hFdef, mul_comm] using this
  have key : ∀ T, 0 ≤ T → γ * ∫ t in (0 : ℝ)..T, F t * h t =
      C + (∫ t in (0 : ℝ)..T, F t * g t) - F T * h T := by
    intro T hT
    have hFac : AbsolutelyContinuousOnInterval F 0 T :=
      (Real.contDiff_exp.comp
        ((contDiff_id.const_smul γ).neg)).contDiffOn.absolutelyContinuousOnInterval
    have hHac : AbsolutelyContinuousOnInterval H 0 T :=
      (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
        ((hg T hT).absolutelyContinuousOnInterval_intervalIntegral (by simp))
    have ibp := hFac.integral_mul_deriv_eq_deriv_mul hHac
    have hdH : ∀ᵐ x, x ∈ Ι (0 : ℝ) T → F x * deriv H x = F x * g x := by
      filter_upwards [(hg T hT).ae_hasDerivAt_integral] with x hx hxI
      have hx' := (hx (uIoc_subset_uIcc hxI) 0 (by simp)).const_add C
      rw [hx'.deriv]
    rw [intervalIntegral.integral_congr_ae hdH] at ibp
    have hdF : ∀ x, deriv F x * H x = -γ * (F x * H x) := by
      intro x; rw [(hFd x).deriv]; ring
    simp_rw [hdF] at ibp
    rw [intervalIntegral.integral_const_mul] at ibp
    have hHh : ∀ x ∈ uIcc (0 : ℝ) T, F x * H x = F x * h x := by
      intro x hx
      rw [uIcc_of_le hT] at hx
      rw [hh x hx.1]
    rw [intervalIntegral.integral_congr hHh] at ibp
    have hH0 : H 0 = C := by simp [hHdef]
    have hF0 : F 0 = 1 := by simp [hFdef]
    have hHT : H T = h T := (hh T hT).symm
    rw [hH0, hF0, hHT] at ibp
    linarith
  have hlimL : Tendsto (fun T => γ * ∫ t in (0 : ℝ)..T, F t * h t) atTop
      (𝓝 (γ * ∫ t in Ioi 0, F t * h t)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hhi tendsto_id).const_mul γ
  have hlimR : Tendsto (fun T => C + (∫ t in (0 : ℝ)..T, F t * g t) - F T * h T) atTop
      (𝓝 (C + (∫ t in Ioi 0, F t * g t) - 0)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id).const_add C).sub hlim
  rw [sub_zero] at hlimR
  exact tendsto_nhds_unique (hlimL.congr' (by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact key T hT)) hlimR

-- A function that is nonnegative on `[0, ∞)`, with integrable discounted function and zero
-- discounted integral, vanishes almost everywhere on `(0, ∞)`.
private theorem ae_eq_zero_of_disc_eq_zero {γ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hi : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0)) (h0 : disc γ f = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), f t = 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-(γ * t)) * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (hf t (le_of_lt ht))
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 h0
  filter_upwards [this] with t ht
  simpa [(Real.exp_pos _).ne'] using ht

private theorem disc_nonneg {γ : ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → 0 ≤ f t) :
    0 ≤ disc γ f := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (Real.exp_pos _).le (hf t (le_of_lt ht))

private theorem disc_mono {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0))
    (hfg : ∀ t, 0 ≤ t → f t ≤ g t) : disc γ f ≤ disc γ g := by
  refine setIntegral_mono_on hf hg measurableSet_Ioi fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (hfg t (le_of_lt ht)) (Real.exp_pos _).le

private theorem disc_const_mul (γ c : ℝ) (f : ℝ → ℝ) :
    disc γ (fun t => c * f t) = c * disc γ f := by
  unfold disc
  rw [← integral_const_mul]
  congr 1
  ext t
  ring

private theorem disc_add {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    disc γ (fun t => f t + g t) = disc γ f + disc γ g := by
  simp only [disc, mul_add]
  exact integral_add hf hg

private theorem disc_sub {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    disc γ (fun t => f t - g t) = disc γ f - disc γ g := by
  simp only [disc, mul_sub]
  exact integral_sub hf hg

private theorem integrableOn_disc_add {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * (f t + g t)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.add hg) (fun t _ => by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi

private theorem integrableOn_disc_sub {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(γ * t)) * g t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * (f t - g t)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.sub hg) (fun t _ => by simp only [Pi.sub_apply]; ring)
    measurableSet_Ioi

private theorem integrableOn_disc_const_mul {γ : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun t => Real.exp (-(γ * t)) * f t) (Ioi 0)) :
    IntegrableOn (fun t => Real.exp (-(γ * t)) * (c * f t)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul c) (fun t _ => by ring) measurableSet_Ioi

private theorem tendsto_disc_zero {γ C : ℝ} (hγ : 0 < γ) {h : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ t → |h t| ≤ C) :
    Tendsto (fun t => Real.exp (-(γ * t)) * h t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.exp (-(γ * t)) * C) atTop (𝓝 (0 * C)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)).mul_const C
  rw [zero_mul] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le

-- The sum over the five states.
theorem sum_agentState (f : AgentState → ℝ) :
    ∑ x, f x = f .s + f .a + f .i + f .r + f .d := by
  rw [show (Finset.univ : Finset AgentState) = {.s, .a, .i, .r, .d} from rfl]
  simp [add_assoc]

namespace IsStateActivityLaw

variable {m : AgentParams} {β : ℝ → ℝ} {ρ μ : ℝ → AgentState → ℝ}

-- The state weights are nonnegative for `t ≥ 0`.
theorem nonneg (h : IsStateActivityLaw m β ρ μ) {t : ℝ} (ht : 0 ≤ t) (x : AgentState) :
    0 ≤ ρ t x :=
  (h.activity_nonneg t ht x).trans (h.activity_le t ht x)

private theorem intervalIntegrable_rho (h : IsStateActivityLaw m β ρ μ) (x : AgentState) {t : ℝ}
    (ht : 0 ≤ t) (c : ℝ) : IntervalIntegrable (fun τ => c * ρ τ x) volume 0 t :=
  (continuousOn_const.mul ((h.continuousOn x).mono (by
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))).intervalIntegrable

private theorem intervalIntegrable_infection (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β)
    {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => m.rateSA * β τ * μ τ .s) volume 0 t := by
  refine IntervalIntegrable.mono_fun' (g := fun τ => (|m.rateSA| * B) * ρ τ .s)
    (h.intervalIntegrable_rho .s ht _) ?_ ?_
  · exact ((measurable_const.mul hβ).mul (h.measurable .s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [uIoc_of_le ht] at hτ
    have hτ0 : 0 ≤ τ := le_of_lt hτ.1
    have h1 := hβb τ hτ0
    have h2 : |μ τ .s| ≤ ρ τ .s := by
      rw [abs_of_nonneg (h.activity_nonneg τ hτ0 _)]; exact h.activity_le τ hτ0 _
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h1))

private theorem intervalIntegrable_flux (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β)
    {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s) volume 0 t :=
  (h.intervalIntegrable_rho .s ht _).add (h.intervalIntegrable_infection hβ hβb ht)

-- For `β` measurable and bounded on `[0, ∞)`, the total weight is conserved for `t ≥ 0`.
theorem sum_eq (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) : ∑ x, ρ t x = ∑ x, ρ 0 x := by
  have hν := h.intervalIntegrable_flux hβ hβb ht
  have hA : IntervalIntegrable (fun τ => m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s -
      (m.rateAI + m.rateAR) * ρ τ .a) volume 0 t :=
    hν.sub (h.intervalIntegrable_rho .a ht _)
  have hI : IntervalIntegrable (fun τ => m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i)
      volume 0 t := (h.intervalIntegrable_rho .a ht _).sub (h.intervalIntegrable_rho .i ht _)
  have hR : IntervalIntegrable (fun τ => m.rateAR * ρ τ .a + m.rateIR * ρ τ .i) volume 0 t :=
    (h.intervalIntegrable_rho .a ht _).add (h.intervalIntegrable_rho .i ht _)
  have hD := h.intervalIntegrable_rho .i ht m.rateID
  have key : (∫ τ in (0 : ℝ)..t, (m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s -
        (m.rateAI + m.rateAR) * ρ τ .a)) +
      (∫ τ in (0 : ℝ)..t, (m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i)) +
      (∫ τ in (0 : ℝ)..t, (m.rateAR * ρ τ .a + m.rateIR * ρ τ .i)) +
      (∫ τ in (0 : ℝ)..t, m.rateID * ρ τ .i) -
      (∫ τ in (0 : ℝ)..t, (m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s)) = 0 := by
    rw [← intervalIntegral.integral_add hA hI, ← intervalIntegral.integral_add (hA.add hI) hR,
      ← intervalIntegral.integral_add ((hA.add hI).add hR) hD,
      ← intervalIntegral.integral_sub (((hA.add hI).add hR).add hD) hν]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun τ _ => by ring)]
    simp
  rw [sum_agentState, sum_agentState, h.s_eq t ht, h.a_eq t ht, h.i_eq t ht, h.r_eq t ht,
    h.d_eq t ht]
  linarith

-- For `β` measurable and bounded on `[0, ∞)` and `t ≥ 0`, each state weight is at most the
-- initial total weight.
theorem le_sum (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {t : ℝ} (ht : 0 ≤ t) (x : AgentState) :
    ρ t x ≤ ∑ y, ρ 0 y := by
  rw [← h.sum_eq hβ hβb ht]
  exact Finset.single_le_sum (fun y _ => h.nonneg ht y) (Finset.mem_univ x)

private theorem integrableOn_disc_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) {c : ℝ → ℝ} (hc : Measurable c) {C : ℝ}
    (hcb : ∀ t, 0 ≤ t → |c t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (c t * ρ t x)) (Ioi 0) := by
  refine integrableOn_disc m.discount_pos (C := C * ∑ y, ρ 0 y) ?_ ?_
  · exact hc.aestronglyMeasurable.mul
      (((h.continuousOn x).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  · intro t ht
    rw [abs_mul, abs_of_nonneg (h.nonneg ht x)]
    exact mul_le_mul (hcb t ht) (h.le_sum hβ hβb ht x) (h.nonneg ht x)
      ((abs_nonneg _).trans (hcb t ht))

private theorem integrableOn_disc_mu (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) {c : ℝ → ℝ} (hc : Measurable c) {C : ℝ}
    (hcb : ∀ t, 0 ≤ t → |c t| ≤ C) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (c t * μ t x)) (Ioi 0) := by
  refine integrableOn_disc m.discount_pos (C := C * ∑ y, ρ 0 y) ?_ ?_
  · exact (hc.mul (h.measurable x)).aestronglyMeasurable
  · intro t ht
    rw [abs_mul, abs_of_nonneg (h.activity_nonneg t ht x)]
    exact mul_le_mul (hcb t ht) ((h.activity_le t ht x).trans (h.le_sum hβ hβb ht x))
      (h.activity_nonneg t ht x) ((abs_nonneg _).trans (hcb t ht))

end IsStateActivityLaw

namespace IsStateActivityLaw

variable {m : AgentParams} {β : ℝ → ℝ} {ρ μ : ℝ → AgentState → ℝ}

private theorem tendsto_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    Tendsto (fun t => Real.exp (-(m.discount * t)) * ρ t x) atTop (𝓝 0) :=
  tendsto_disc_zero m.discount_pos (C := ∑ y, ρ 0 y) fun t ht => by
    rw [abs_of_nonneg (h.nonneg ht x)]; exact h.le_sum hβ hβb ht x

private theorem integrableOn_rho (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * ρ t x) (Ioi 0) := by
  refine (h.integrableOn_disc_rho hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
    (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi

private theorem integrableOn_flux (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (β t * μ t .s)) (Ioi 0) :=
  h.integrableOn_disc_mu hβ hβb .s hβ hβb

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the susceptible
-- equation.
private theorem disc_s (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .s) =
      ρ 0 .s - m.baselineRate * disc m.discount (fun t => ρ t .s) -
        m.rateSA * disc m.discount (fun t => β t * μ t .s) := by
  have i1 := integrableOn_disc_const_mul (-m.baselineRate) (h.integrableOn_rho hβ hβb .s)
  have i2 := integrableOn_disc_const_mul m.rateSA (h.integrableOn_flux hβ hβb)
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .s)
    (g := fun τ => -m.baselineRate * ρ τ .s - m.rateSA * (β τ * μ τ .s)) (h := fun t => ρ t .s)
    (fun t ht => ((h.intervalIntegrable_flux hβ hβb ht).neg).congr (fun τ _ => by
      simp only [Pi.neg_apply]; ring))
    (integrableOn_disc_sub i1 i2) (h.integrableOn_rho hβ hβb .s)
    (fun t ht => by
      rw [h.s_eq t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      congr 1; congr 1; ext τ; ring)
    (h.tendsto_rho hβ hβb .s)
  rw [this, disc_sub i1 i2, disc_const_mul, disc_const_mul]
  ring

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the equation of
-- the infectious state without symptoms.
private theorem disc_a (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .a) =
      ρ 0 .a + m.baselineRate * disc m.discount (fun t => ρ t .s) +
        m.rateSA * disc m.discount (fun t => β t * μ t .s) -
        (m.rateAI + m.rateAR) * disc m.discount (fun t => ρ t .a) := by
  have i1 := integrableOn_disc_const_mul m.baselineRate (h.integrableOn_rho hβ hβb .s)
  have i2 := integrableOn_disc_const_mul m.rateSA (h.integrableOn_flux hβ hβb)
  have i3 := integrableOn_disc_const_mul (m.rateAI + m.rateAR) (h.integrableOn_rho hβ hβb .a)
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .a)
    (g := fun τ => m.baselineRate * ρ τ .s + m.rateSA * (β τ * μ τ .s) -
      (m.rateAI + m.rateAR) * ρ τ .a) (h := fun t => ρ t .a)
    (fun t ht => ((h.intervalIntegrable_flux hβ hβb ht).sub
      (h.intervalIntegrable_rho .a ht (m.rateAI + m.rateAR))).congr (fun τ _ => by ring))
    (integrableOn_disc_sub (integrableOn_disc_add i1 i2) i3) (h.integrableOn_rho hβ hβb .a)
    (fun t ht => by rw [h.a_eq t ht]; congr 1; congr 1; ext τ; ring)
    (h.tendsto_rho hβ hβb .a)
  rw [this, disc_sub (integrableOn_disc_add i1 i2) i3, disc_add i1 i2, disc_const_mul,
    disc_const_mul, disc_const_mul]
  ring

-- For `β` measurable and bounded on `[0, ∞)`: the discounted (Laplace) form of the symptomatic
-- equation.
private theorem disc_i (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) :
    m.discount * disc m.discount (fun t => ρ t .i) =
      ρ 0 .i + m.rateAI * disc m.discount (fun t => ρ t .a) -
        (m.rateIR + m.rateID) * disc m.discount (fun t => ρ t .i) := by
  have hi1 : IntegrableOn (fun t => m.rateAI * (Real.exp (-(m.discount * t)) * ρ t .a)) (Ioi 0) :=
    (h.integrableOn_rho hβ hβb .a).const_mul m.rateAI
  have hi2 : IntegrableOn
      (fun t => (m.rateIR + m.rateID) * (Real.exp (-(m.discount * t)) * ρ t .i)) (Ioi 0) :=
    (h.integrableOn_rho hβ hβb .i).const_mul (m.rateIR + m.rateID)
  have := disc_eq_of_integral (γ := m.discount) (C := ρ 0 .i)
    (g := fun τ => m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i) (h := fun t => ρ t .i)
    (fun t ht => (h.intervalIntegrable_rho .a ht _).sub (h.intervalIntegrable_rho .i ht _))
    (IntegrableOn.congr_fun (hi1.sub hi2) (fun t _ => by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi)
    (h.integrableOn_rho hβ hβb .i) (fun t ht => h.i_eq t ht) (h.tendsto_rho hβ hβb .i)
  have hg : disc m.discount (fun τ => m.rateAI * ρ τ .a - (m.rateIR + m.rateID) * ρ τ .i) =
      m.rateAI * disc m.discount (fun t => ρ t .a) -
        (m.rateIR + m.rateID) * disc m.discount (fun t => ρ t .i) := by
    simp only [disc]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2]
    congr 1; ext t; ring
  rw [this, hg]
  ring

-- For `β` and `α` measurable and bounded on `[0, ∞)`: the cost identity.
private theorem cost_eq (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {α : ℝ → ℝ} (hα : Measurable α) {A : ℝ}
    (hαb : ∀ t, 0 ≤ t → |α t| ≤ A) :
    cost m α ρ μ =
      disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α t) * μ t .s) +
        m.baselineRate * phiBarA m * disc m.discount (fun t => ρ t .s) +
        disc m.discount (fun t => (1 - α t) * (μ t .a + μ t .i)) +
        (phiBarA m * ρ 0 .a + phiBarI m * ρ 0 .i + ρ 0 .r * m.terminalCost .r +
          ρ 0 .d * m.terminalCost .d) := by
  have i1 : IntegrableOn (fun t => Real.exp (-(m.discount * t)) *
      ((m.rateSA * phiBarA m * β t - α t) * μ t .s)) (Ioi 0) :=
    h.integrableOn_disc_mu hβ hβb .s ((measurable_const.mul hβ).sub hα)
      (C := |m.rateSA * phiBarA m| * B + A) fun t ht => by
        refine (abs_sub _ _).trans (add_le_add ?_ (hαb t ht))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hβb t ht) (abs_nonneg _)
  have i2a := h.integrableOn_disc_mu hβ hβb .a (c := fun t => 1 - α t) (measurable_const.sub hα)
    (C := 1 + A) fun t ht => (abs_sub _ _).trans (add_le_add (by simp) (hαb t ht))
  have i2i := h.integrableOn_disc_mu hβ hβb .i (c := fun t => 1 - α t) (measurable_const.sub hα)
    (C := 1 + A) fun t ht => (abs_sub _ _).trans (add_le_add (by simp) (hαb t ht))
  have i2 : IntegrableOn (fun t => Real.exp (-(m.discount * t)) *
      ((1 - α t) * (μ t .a + μ t .i))) (Ioi 0) :=
    IntegrableOn.congr_fun (i2a.add i2i) (fun t _ => by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have i3 := integrableOn_disc_const_mul (m.healthCost .a + m.rateAR * m.terminalCost .r)
    (h.integrableOn_rho hβ hβb .a)
  have i4 := integrableOn_disc_const_mul
    (m.healthCost .i + m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d)
    (h.integrableOn_rho hβ hβb .i)
  have i5 := integrableOn_disc_const_mul (m.rateSA * phiBarA m) (h.integrableOn_flux hβ hβb)
  have hint : (∫ t in Ioi 0, Real.exp (-(m.discount * t)) *
      (-α t * μ t .s + (m.healthCost .a * ρ t .a + (1 - α t) * μ t .a) +
        (m.healthCost .i * ρ t .i + (1 - α t) * μ t .i) +
        m.rateAR * m.terminalCost .r * ρ t .a +
        (m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) * ρ t .i)) =
      disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α t) * μ t .s +
          (1 - α t) * (μ t .a + μ t .i) +
          (m.healthCost .a + m.rateAR * m.terminalCost .r) * ρ t .a +
          (m.healthCost .i + m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d) *
            ρ t .i -
          m.rateSA * phiBarA m * (β t * μ t .s)) := by
    unfold disc
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    ring
  rw [disc_sub (integrableOn_disc_add (integrableOn_disc_add (integrableOn_disc_add i1 i2) i3)
      i4) i5, disc_add (integrableOn_disc_add (integrableOn_disc_add i1 i2) i3) i4,
    disc_add (integrableOn_disc_add i1 i2) i3, disc_add i1 i2, disc_const_mul, disc_const_mul,
    disc_const_mul] at hint
  have Ha := h.disc_a hβ hβb
  have Hi := h.disc_i hβ hβb
  have hd0 := m.discount_pos
  have hIR := m.rateIR_nonneg
  have hID := m.rateID_nonneg
  have hAI := m.rateAI_nonneg
  have hAR := m.rateAR_nonneg
  have e1 : phiBarI m * (m.discount + (m.rateIR + m.rateID)) =
      m.healthCost .i + m.rateIR * m.terminalCost .r + m.rateID * m.terminalCost .d := by
    have : m.discount + m.rateIR + m.rateID ≠ 0 := by positivity
    unfold phiBarI
    field_simp
    ring
  have e2 : phiBarA m * (m.discount + (m.rateAI + m.rateAR)) =
      m.healthCost .a + m.rateAI * phiBarI m + m.rateAR * m.terminalCost .r := by
    have : m.discount + m.rateAI + m.rateAR ≠ 0 := by positivity
    unfold phiBarA
    field_simp
    ring
  unfold cost
  rw [hint]
  linear_combination (-(disc m.discount fun t => ρ t .i)) * e1 + phiBarI m * Hi -
    (disc m.discount fun t => ρ t .a) * e2 + phiBarA m * Ha

end IsStateActivityLaw

/-! ### Feedback laws, optimality and stationary laws -/

-- A feedback law: an activity `u t x ∈ [0, 1]` in each state, measurable in time.
structure IsFeedbackLaw (u : ℝ → AgentState → ℝ) : Prop where
  /-- The activity in each state is measurable in time. -/
  measurable : ∀ x, Measurable fun t => u t x
  /-- The activity is nonnegative. -/
  nonneg : ∀ t x, 0 ≤ u t x
  /-- The activity is at most `1`. -/
  le_one : ∀ t x, u t x ≤ 1

-- The stationary feedback law with activity `c` for a susceptible and isolation otherwise.
def isolatingLaw (c : ℝ) : ℝ → AgentState → ℝ := fun _ x => if x = .s then c else 0

-- The costs of the state–activity laws from the initial weights `p₀`.
def costs (m : AgentParams) (β α : ℝ → ℝ) (p₀ : AgentState → ℝ) : Set ℝ :=
  {J | ∃ ρ μ, IsStateActivityLaw m β ρ μ ∧ ρ 0 = p₀ ∧ J = cost m α ρ μ}

/-- **Optimal feedback law and value in the presymptomatic-spread epidemic mean-field game.**
For agent parameters `m`, mean-field processes `β` and `α`, initial weights `p₀` and a real `v`,
the feedback law `u` is optimal from `p₀` with value `v` when `u` is measurable in time with
values in `[0, 1]`, `u` has a state–activity law from `p₀` (state weights `ρ` with `ρ 0 = p₀`
forming a state–activity law with the activity weights `μ_t(x) = u(t, x) ρ_t(x)`), every such
law has cost `v`, and `v` is the least cost of the state–activity laws from `p₀`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (the best response
`Ψ(β, α) = arg min_U J(U; β, α)` over feedback laws, Remark 2) and Section III.A (the value
function (3)). -/
def IsOptimalFrom (m : AgentParams) (β α : ℝ → ℝ) (u : ℝ → AgentState → ℝ) (p₀ : AgentState → ℝ)
    (v : ℝ) : Prop :=
  IsFeedbackLaw u ∧
    (∃ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) ∧ ρ 0 = p₀) ∧
    (∀ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) → ρ 0 = p₀ →
      cost m α ρ (fun t x => u t x * ρ t x) = v) ∧
    IsLeast (costs m β α p₀) v

-- The generator of the agent's chain when a susceptible's infection activity is `b`.
def generator (m : AgentParams) (b : ℝ) : Matrix AgentState AgentState ℝ := fun x y =>
  match x, y with
  | .s, .s => -(m.baselineRate + m.rateSA * b)
  | .s, .a => m.baselineRate + m.rateSA * b
  | .a, .a => -(m.rateAI + m.rateAR)
  | .a, .i => m.rateAI
  | .a, .r => m.rateAR
  | .i, .i => -(m.rateIR + m.rateID)
  | .i, .r => m.rateIR
  | .i, .d => m.rateID
  | _, _ => 0

-- The generator is a rate matrix for `b ≥ 0`.
theorem isRateMatrix_generator (m : AgentParams) {b : ℝ} (hb : 0 ≤ b) :
    IsRateMatrix (generator m b) where
  nonneg_of_ne := by
    intro x y hxy
    have := m.rateSA_nonneg; have := m.rateAI_nonneg; have := m.rateIR_nonneg
    have := m.rateID_nonneg; have := m.baselineRate_nonneg; have := m.rateAR_nonneg
    cases x <;> cases y <;> first | exact absurd rfl hxy | (simp only [generator]; positivity)
  sum_row := by
    intro x
    cases x <;> simp [sum_agentState, generator]

open scoped Matrix.Norms.Elementwise in
private theorem hasDerivAt_vecMul_ctmcTransition (Q : Matrix AgentState AgentState ℝ)
    (p₀ : AgentState → ℝ) (x : AgentState) (t : ℝ) :
    HasDerivAt (fun t => (p₀ ᵥ* ctmcTransition Q t) x)
      (((p₀ ᵥ* ctmcTransition Q t) ᵥ* Q) x) t := by
  have hP : ∀ y, HasDerivAt (fun t => ctmcTransition Q t y x)
      ((ctmcTransition Q t * Q) y x) t := by
    intro y
    let coord : Matrix AgentState AgentState ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AgentState => ℝ) x).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AgentState => AgentState → ℝ) y)
    exact coord.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctmcTransition_forward Q t)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => (hP y).const_mul (p₀ y))
  rw [Matrix.vecMul_vecMul]
  simpa only [Matrix.vecMul, dotProduct] using hsum

-- For `β ≥ 0` and `c ∈ [0, 1]`, the stationary feedback law `isolatingLaw c` under the constant
-- mean field `β` has a state–activity law from any nonnegative initial weights: the weights
-- `p₀ ᵥ* exp (t Q)` of the chain.
theorem exists_law_isolatingLaw (m : AgentParams) {β c : ℝ} (hβ : 0 ≤ β) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ ρ, IsStateActivityLaw m (fun _ => β) ρ (fun t x => isolatingLaw c t x * ρ t x) ∧
      ρ 0 = p₀ ∧ ∀ x, Continuous fun t => ρ t x := by
  set Q := generator m (β * c) with hQdef
  have hQ := isRateMatrix_generator m (mul_nonneg hβ hc0)
  set ρ : ℝ → AgentState → ℝ := fun t => p₀ ᵥ* ctmcTransition Q t with hρ
  have hd : ∀ x t, HasDerivAt (fun t => ρ t x) ((ρ t ᵥ* Q) x) t :=
    fun x t => hasDerivAt_vecMul_ctmcTransition Q p₀ x t
  have hcont : ∀ x, Continuous fun t => ρ t x :=
    fun x => continuous_iff_continuousAt.2 fun t => (hd x t).continuousAt
  have hcontd : ∀ x, Continuous fun t => (ρ t ᵥ* Q) x := by
    intro x
    simp only [Matrix.vecMul, dotProduct]
    have := hcont
    fun_prop
  have hftc : ∀ x t, ρ t x = ρ 0 x + ∫ τ in (0 : ℝ)..t, (ρ τ ᵥ* Q) x := by
    intro x t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd x τ)
      ((hcontd x).intervalIntegrable 0 t)]
    ring
  have hnn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ t x := by
    intro t ht x
    simp only [hρ, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hp₀ y) (hQ.ctmcTransition_nonneg ht y x)
  have hu : ∀ t x, 0 ≤ isolatingLaw c t x ∧ isolatingLaw c t x ≤ 1 := by
    intro t x
    unfold isolatingLaw
    split_ifs
    · exact ⟨hc0, hc1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgen : ∀ t, (ρ t ᵥ* Q) .s = -(m.baselineRate * ρ t .s + m.rateSA * β * (c * ρ t .s)) ∧
      (ρ t ᵥ* Q) .a = m.baselineRate * ρ t .s + m.rateSA * β * (c * ρ t .s) -
        (m.rateAI + m.rateAR) * ρ t .a ∧
      (ρ t ᵥ* Q) .i = m.rateAI * ρ t .a - (m.rateIR + m.rateID) * ρ t .i ∧
      (ρ t ᵥ* Q) .r = m.rateAR * ρ t .a + m.rateIR * ρ t .i ∧
      (ρ t ᵥ* Q) .d = m.rateID * ρ t .i := by
    intro t
    simp only [Matrix.vecMul, dotProduct, sum_agentState, hQdef, generator]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  refine ⟨ρ, ⟨fun x => (hcont x).continuousOn, fun x => measurable_const.mul (hcont x).measurable,
    fun t ht x => mul_nonneg (hu t x).1 (hnn t ht x),
    fun t ht x => mul_le_of_le_one_left (hnn t ht x) (hu t x).2, ?_, ?_, ?_, ?_, ?_⟩, ?_, hcont⟩
  · intro t _
    rw [hftc .s t, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [(hgen τ).1, isolatingLaw, ↓reduceIte]
  · intro t _
    rw [hftc .a t]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [(hgen τ).2.1, isolatingLaw, ↓reduceIte]
  · intro t _
    rw [hftc .i t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.1
  · intro t _
    rw [hftc .r t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.2.1
  · intro t _
    rw [hftc .d t]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (hgen τ).2.2.2.2
  · simp [hρ, ctmcTransition_zero]

/-! ### The agent's problem under a constant mean field -/

private theorem disc_congr {γ : ℝ} {f g : ℝ → ℝ} (hfg : ∀ t, 0 ≤ t → f t = g t) :
    disc γ f = disc γ g := by
  unfold disc
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hfg t (le_of_lt ht)]

private theorem disc_eq_zero_of_ae {γ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ᵐ t ∂volume.restrict (Ioi 0), f t = 0) : disc γ f = 0 := by
  unfold disc
  exact integral_eq_zero_of_ae (by filter_upwards [hf] with t ht; simp [ht])

-- For `β` measurable and bounded on `[0, ∞)`: if the discounted activity of the infected states
-- vanishes, they are inactive almost everywhere.
private theorem IsStateActivityLaw.ae_isolated {m : AgentParams} {β : ℝ → ℝ}
    {ρ μ : ℝ → AgentState → ℝ} (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (hz : disc m.discount (fun t => μ t .a + μ t .i) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 := by
  have hint : ∀ x, IntegrableOn (fun t => Real.exp (-(m.discount * t)) * μ t x) (Ioi 0) :=
    fun x => (h.integrableOn_disc_mu hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
      (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hae := ae_eq_zero_of_disc_eq_zero
    (fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    (integrableOn_disc_add (hint .a) (hint .i)) hz
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have h1 := h.activity_nonneg t (le_of_lt ht0) .a
  have h2 := h.activity_nonneg t (le_of_lt ht0) .i
  constructor <;> linarith

theorem isFeedbackLaw_isolatingLaw {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsFeedbackLaw (isolatingLaw c) where
  measurable _ := measurable_const
  nonneg t x := by unfold isolatingLaw; split_ifs <;> linarith
  le_one t x := by unfold isolatingLaw; split_ifs <;> linarith

namespace IsStateActivityLaw

variable {m : AgentParams} {ρ μ : ℝ → AgentState → ℝ}

private theorem integrableOn_mu {β : ℝ → ℝ} (h : IsStateActivityLaw m β ρ μ) (hβ : Measurable β)
    {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (x : AgentState) :
    IntegrableOn (fun t => Real.exp (-(m.discount * t)) * μ t x) (Ioi 0) :=
  (h.integrableOn_disc_mu hβ hβb x (c := fun _ => 1) measurable_const (C := 1)
    (fun _ _ => by simp)).congr_fun (fun t _ => by simp) measurableSet_Ioi

-- With no initial susceptible weight and an infectious activity `β ≥ 0` on `[0, ∞)`, the
-- susceptible weight and activity vanish for `t ≥ 0`.
private theorem s_eq_zero {β : ℝ → ℝ} (hβ : ∀ t, 0 ≤ t → 0 ≤ β t)
    (h : IsStateActivityLaw m β ρ μ) (h0 : ρ 0 .s = 0) {t : ℝ} (ht : 0 ≤ t) :
    ρ t .s = 0 ∧ μ t .s = 0 := by
  have h1 := h.s_eq t ht
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, (m.baselineRate * ρ τ .s + m.rateSA * β τ * μ τ .s) :=
    intervalIntegral.integral_nonneg ht fun τ hτ =>
      add_nonneg (mul_nonneg m.baselineRate_nonneg (h.nonneg hτ.1 _))
        (mul_nonneg (mul_nonneg m.rateSA_nonneg (hβ τ hτ.1)) (h.activity_nonneg τ hτ.1 _))
  have h2 := h.nonneg ht .s
  have hρ : ρ t .s = 0 := by rw [h0] at h1; linarith
  refine ⟨hρ, le_antisymm ?_ (h.activity_nonneg t ht _)⟩
  rw [← hρ]
  exact h.activity_le t ht _

-- A law under one infectious activity is a law under another that agrees with it wherever the
-- susceptible activity is not zero.
theorem congr_beta {β β' : ℝ → ℝ} (h : IsStateActivityLaw m β ρ μ)
    (hββ' : ∀ t, 0 ≤ t → β t * μ t .s = β' t * μ t .s) : IsStateActivityLaw m β' ρ μ := by
  have hint : ∀ t, 0 ≤ t → ∀ g : ℝ → ℝ,
      (∫ τ in (0 : ℝ)..t, (g τ + m.rateSA * β τ * μ τ .s)) =
        ∫ τ in (0 : ℝ)..t, (g τ + m.rateSA * β' τ * μ τ .s) := by
    intro t ht g
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht] at hτ
    simp only [mul_assoc, hββ' τ hτ.1]
  refine ⟨h.continuousOn, h.measurable, h.activity_nonneg, h.activity_le, fun t ht => ?_,
    fun t ht => ?_, h.i_eq, h.r_eq, h.d_eq⟩
  · rw [h.s_eq t ht, hint t ht]
  · rw [h.a_eq t ht]
    congr 1
    have := hint t ht (fun τ => m.baselineRate * ρ τ .s - (m.rateAI + m.rateAR) * ρ τ .a)
    convert this using 2 <;> ext τ <;> ring

-- For `β` measurable and bounded on `[0, ∞)`: the cost under a constant activity reward `α`.
private theorem cost_eq_constReward {β : ℝ → ℝ} (h : IsStateActivityLaw m β ρ μ)
    (hβ : Measurable β) {B : ℝ} (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) (α : ℝ) :
    cost m (fun _ => α) ρ μ =
      disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α) * μ t .s) +
        m.baselineRate * phiBarA m * disc m.discount (fun t => ρ t .s) +
        (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) +
        (phiBarA m * ρ 0 .a + phiBarI m * ρ 0 .i + ρ 0 .r * m.terminalCost .r +
          ρ 0 .d * m.terminalCost .d) := by
  rw [h.cost_eq hβ hβb measurable_const (A := |α|) (fun _ _ => le_rfl),
    ← disc_const_mul m.discount (1 - α)]

-- Under a constant infectious activity `β`: `(γ + η) L[ρ(s)] = ρ₀(s) - λ^{SA} β L[μ(s)]` and
-- `(γ + η + λ^{SA} β) L[μ(s)] ≤ ρ₀(s)`.
private theorem disc_mu_s_le {β : ℝ} (h : IsStateActivityLaw m (fun _ => β) ρ μ) :
    (m.discount + m.baselineRate) * disc m.discount (fun t => ρ t .s) =
        ρ 0 .s - m.rateSA * β * disc m.discount (fun t => μ t .s) ∧
      (m.discount + m.baselineRate + m.rateSA * β) * disc m.discount (fun t => μ t .s) ≤
        ρ 0 .s := by
  have hs := h.disc_s measurable_const (B := |β|) (fun _ _ => le_rfl)
  rw [disc_const_mul] at hs
  have hle : disc m.discount (fun t => μ t .s) ≤ disc m.discount (fun t => ρ t .s) :=
    disc_mono (h.integrableOn_mu measurable_const (B := |β|) (fun _ _ => le_rfl) .s)
      (h.integrableOn_rho measurable_const (B := |β|) (fun _ _ => le_rfl) .s)
      fun t ht => h.activity_le t ht _
  have hγ : 0 ≤ m.discount + m.baselineRate := by
    have := m.discount_pos; have := m.baselineRate_nonneg; positivity
  have := mul_le_mul_of_nonneg_left hle hγ
  constructor
  · linarith
  · nlinarith

end IsStateActivityLaw

open IsStateActivityLaw in
-- Packaging of optimality.
private theorem isOptimalFrom_of {m : AgentParams} {β α : ℝ → ℝ} {u : ℝ → AgentState → ℝ}
    {p₀ : AgentState → ℝ} {v : ℝ} (hu : IsFeedbackLaw u)
    (hex : ∃ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) ∧ ρ 0 = p₀)
    (hval : ∀ ρ, IsStateActivityLaw m β ρ (fun t x => u t x * ρ t x) → ρ 0 = p₀ →
      cost m α ρ (fun t x => u t x * ρ t x) = v)
    (hlow : ∀ ρ μ, IsStateActivityLaw m β ρ μ → ρ 0 = p₀ → v ≤ cost m α ρ μ) :
    IsOptimalFrom m β α u p₀ v := by
  refine ⟨hu, hex, hval, ?_, ?_⟩
  · obtain ⟨ρ, hρ, h0⟩ := hex
    exact ⟨ρ, _, hρ, h0, (hval ρ hρ h0).symm⟩
  · rintro J ⟨ρ, μ, hρ, h0, rfl⟩
    exact hlow ρ μ hρ h0

-- Zeroing the activity of the infected states keeps a state–activity law.
private theorem IsStateActivityLaw.isolate {m : AgentParams} {β : ℝ → ℝ}
    {ρ μ : ℝ → AgentState → ℝ} (h : IsStateActivityLaw m β ρ μ) :
    IsStateActivityLaw m β ρ (fun t x => if x = .s then μ t .s else 0) := by
  refine ⟨h.continuousOn, fun x => ?_, fun t ht x => ?_, fun t ht x => ?_, h.s_eq, h.a_eq, h.i_eq,
    h.r_eq, h.d_eq⟩
  · by_cases hx : x = .s
    · simpa [hx] using h.measurable .s
    · simp only [hx, ↓reduceIte]; exact measurable_const
  · split_ifs
    · exact h.activity_nonneg t ht _
    · exact le_rfl
  · split_ifs with hx
    · subst hx; exact h.activity_le t ht _
    · exact h.nonneg ht x

-- For `β` measurable and bounded on `[0, ∞)` and a constant reward `α < 1`, an optimal law
-- isolates infected agents almost everywhere.
private theorem ae_isolate_of_isLeast {m : AgentParams} {β : ℝ → ℝ} (hβ : Measurable β) {B : ℝ}
    (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {α : ℝ} (hα : α < 1) {ρ μ : ℝ → AgentState → ℝ}
    (h : IsStateActivityLaw m β ρ μ) {p₀ : AgentState → ℝ} (h0 : ρ 0 = p₀)
    (hmin : IsLeast (costs m β (fun _ => α) p₀) (cost m (fun _ => α) ρ μ)) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 := by
  have hl := hmin.2 ⟨ρ, _, h.isolate, h0, rfl⟩
  rw [h.cost_eq_constReward hβ hβb, h.isolate.cost_eq_constReward hβ hβb] at hl
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hl
  rw [disc_eq_zero_of_ae (Eventually.of_forall fun _ => rfl), mul_zero, add_zero] at hl
  have hz : disc m.discount (fun t => μ t .a + μ t .i) = 0 := by
    have h1 : 0 ≤ disc m.discount (fun t => μ t .a + μ t .i) :=
      disc_nonneg fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _)
    have h2 : (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) ≤ 0 := by linarith
    nlinarith
  exact h.ae_isolated hβ hβb hz

-- From any nonnegative initial law `p₀` with no susceptible weight, under an infectious activity
-- `β` measurable with `0 ≤ β ≤ B` on `[0, ∞)` and a constant reward `α ≤ 1`: isolation is optimal,
-- with value `φ̄(a) p₀(a) + φ̄(i) p₀(i) + φ(r) p₀(r) + φ(d) p₀(d)`, and every optimal law isolates
-- almost everywhere when `α < 1`.
private theorem infected_isolate (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β) {B : ℝ}
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hβb : ∀ t, 0 ≤ t → |β t| ≤ B) {α : ℝ} (hα : α ≤ 1)
    (p₀ : AgentState → ℝ) (hp₀ : ∀ x, 0 ≤ p₀ x) (hs : p₀ .s = 0) :
    IsOptimalFrom m β (fun _ => α) (isolatingLaw 0) p₀
        (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
          p₀ .d * m.terminalCost .d) ∧
      (α < 1 → ∀ ρ μ, IsStateActivityLaw m β ρ μ → ρ 0 = p₀ →
        cost m (fun _ => α) ρ μ = phiBarA m * p₀ .a + phiBarI m * p₀ .i +
          p₀ .r * m.terminalCost .r + p₀ .d * m.terminalCost .d →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) := by
  have key : ∀ ρ μ, IsStateActivityLaw m β ρ μ → ρ 0 = p₀ →
      cost m (fun _ => α) ρ μ = (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) +
        (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
          p₀ .d * m.terminalCost .d) := by
    intro ρ μ h h0
    have hz := fun t (ht : 0 ≤ t) => h.s_eq_zero hβ0 (by rw [h0, hs]) ht
    rw [h.cost_eq_constReward hβ hβb, disc_eq_zero_of_ae (f := fun t => _ * μ t .s)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [(hz t (le_of_lt ht)).2, mul_zero]),
      disc_eq_zero_of_ae (f := fun t => ρ t .s)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hz t (le_of_lt ht)).1), h0]
    ring
  have hY : ∀ ρ μ, IsStateActivityLaw m β ρ μ →
      0 ≤ disc m.discount (fun t => μ t .a + μ t .i) := fun ρ μ h =>
    disc_nonneg fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _)
  have hopt : IsOptimalFrom m β (fun _ => α) (isolatingLaw 0) p₀
      (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
        p₀ .d * m.terminalCost .d) := by
    refine isOptimalFrom_of (isFeedbackLaw_isolatingLaw le_rfl zero_le_one) ?_ ?_ ?_
    · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m (β := 0) le_rfl le_rfl zero_le_one hp₀
      exact ⟨ρ, h.congr_beta fun t _ => by simp [isolatingLaw], h0⟩
    · intro ρ h h0
      rw [key ρ _ h h0, disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])]
      ring
    · intro ρ μ h h0
      rw [key ρ μ h h0]
      nlinarith [hY ρ μ h]
  refine ⟨hopt, fun hα1 ρ μ h h0 hc => ae_isolate_of_isLeast hβ hβb hα1 h h0 ?_⟩
  rw [hc]
  exact hopt.2.2.2

-- From the susceptible state under a constant infectious activity `β ≥ 0` and reward `α ≤ 1`:
-- with `κ = λ^{SA} β φ̄(a) γ`, full activity is optimal if `κ < α (γ + η)`, with value
-- `((λ^{SA} β + η) φ̄(a) - α) / (λ^{SA} β + γ + η)`, and isolation if `α (γ + η) ≤ κ`, with value
-- `η φ̄(a) / (γ + η)`; the optimal activity is unique almost everywhere when `α < 1`, except for a
-- susceptible agent at `κ = α (γ + η)`.
private theorem susceptible_threshold (m : AgentParams) {β α : ℝ} (hβ : 0 ≤ β) (hα : α ≤ 1) :
    (m.rateSA * β * phiBarA m * m.discount < α * (m.discount + m.baselineRate) →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
          (((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
            (m.rateSA * β + m.discount + m.baselineRate)) ∧
        (α < 1 → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = ((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
            (m.rateSA * β + m.discount + m.baselineRate) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0)) ∧
    (α * (m.discount + m.baselineRate) ≤ m.rateSA * β * phiBarA m * m.discount →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1)
          (m.baselineRate * phiBarA m / (m.discount + m.baselineRate)) ∧
        (α < 1 → ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = m.baselineRate * phiBarA m / (m.discount + m.baselineRate) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 ∧
            (α * (m.discount + m.baselineRate) < m.rateSA * β * phiBarA m * m.discount →
              μ t .s = 0)) ∧
        (α * (m.discount + m.baselineRate) = m.rateSA * β * phiBarA m * m.discount →
          ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          (∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) →
          cost m (fun _ => α) ρ μ = m.baselineRate * phiBarA m /
            (m.discount + m.baselineRate))) := by
  set c := m.rateSA * β * phiBarA m * m.discount - α * (m.discount + m.baselineRate) with hc
  set E := m.discount + m.baselineRate with hE
  set G := m.rateSA * β + m.discount + m.baselineRate with hG
  have hE0 : 0 < E := by have := m.discount_pos; have := m.baselineRate_nonneg; positivity
  have hG0 : 0 < G := by
    have := m.rateSA_nonneg; have := m.discount_pos; have := m.baselineRate_nonneg; positivity
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => β) t| ≤ |β| := fun _ _ => le_rfl
  have hpos : ∀ x, (0 : ℝ) ≤ (Pi.single AgentState.s (1 : ℝ) : AgentState → ℝ) x := fun x => by
    by_cases hx : x = .s <;> simp [hx]
  -- `E · cost = η φ̄(a) + c X + E (1 - α) Y`, with `X = L[μ(s)]` and `Y = L[μ(a) + μ(i)]`
  have key : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
      E * cost m (fun _ => α) ρ μ = m.baselineRate * phiBarA m +
        c * disc m.discount (fun t => μ t .s) +
        E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) := by
    intro ρ μ h h0
    have hd := h.disc_mu_s_le
    rw [h0] at hd
    simp only [Pi.single_eq_same] at hd
    rw [h.cost_eq_constReward measurable_const hB, h0,
      show (fun t => (m.rateSA * phiBarA m * β - α) * μ t .s) =
        fun t => (m.rateSA * phiBarA m * β - α) * μ t .s from rfl, disc_const_mul]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_mul,
      add_zero]
    linear_combination (m.baselineRate * phiBarA m) * hd.1
  have hX0 : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      0 ≤ disc m.discount (fun t => μ t .s) := fun ρ μ h =>
    disc_nonneg fun t ht => h.activity_nonneg t ht _
  have hXG : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
      G * disc m.discount (fun t => μ t .s) ≤ 1 := by
    intro ρ μ h h0
    have := h.disc_mu_s_le.2
    rw [h0] at this
    simpa [hG, add_comm, add_left_comm, add_assoc] using this
  have hY0 : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      0 ≤ disc m.discount (fun t => μ t .a + μ t .i) := fun ρ μ h =>
    disc_nonneg fun t ht => add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _)
  have hYae : ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ →
      disc m.discount (fun t => μ t .a + μ t .i) = 0 →
      ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 := by
    intro ρ μ h hz
    exact h.ae_isolated measurable_const hB hz
  -- the values: `E v₁ = η φ̄(a) + c / G` and `E v₀ = η φ̄(a)`
  have hv1 : E * (((m.rateSA * β + m.baselineRate) * phiBarA m - α) / G) =
      m.baselineRate * phiBarA m + c / G := by
    have hGne := hG0.ne'
    field_simp
    rw [hc, hE, hG]
    ring
  refine ⟨fun hlt => ⟨isOptimalFrom_of (isFeedbackLaw_isolatingLaw zero_le_one le_rfl) ?_ ?_ ?_,
    ?_⟩, fun hle => ⟨isOptimalFrom_of (isFeedbackLaw_isolatingLaw le_rfl zero_le_one) ?_ ?_ ?_,
    ?_, ?_⟩⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m hβ zero_le_one le_rfl hpos
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    have hk := key ρ _ h h0
    have hd := h.disc_mu_s_le.1
    rw [h0] at hd
    simp only [Pi.single_eq_same] at hd
    have e2 : disc m.discount (fun t => isolatingLaw 1 t .s * ρ t .s) =
        disc m.discount (fun t => ρ t .s) := disc_congr fun t _ => by simp [isolatingLaw]
    have e3 : disc m.discount
        (fun t => isolatingLaw 1 t .a * ρ t .a + isolatingLaw 1 t .i * ρ t .i) = 0 :=
      disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])
    rw [e2, e3, mul_zero, add_zero] at hk
    rw [e2] at hd
    have hX : disc m.discount (fun t => ρ t .s) = 1 / G := by
      rw [eq_div_iff hG0.ne', hG]; linarith
    rw [hX] at hk
    have : E * cost m (fun _ => α) ρ (fun t x => isolatingLaw 1 t x * ρ t x) =
        E * (((m.rateSA * β + m.baselineRate) * phiBarA m - α) / G) := by
      rw [hk, hv1]; ring
    exact mul_left_cancel₀ hE0.ne' this
  · intro ρ μ h h0
    have hk := key ρ μ h h0
    have h1 := hXG ρ μ h h0
    have h2 := hY0 ρ μ h
    have hcl : c < 0 := by rw [hc]; linarith
    have h3 : c / G ≤ c * disc m.discount (fun t => μ t .s) := by
      rw [div_le_iff₀ hG0]; nlinarith
    have h4 : 0 ≤ E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (mul_nonneg hE0.le (by linarith)) h2
    have : E * (((m.rateSA * β + m.baselineRate) * phiBarA m - α) / G) ≤
        E * cost m (fun _ => α) ρ μ := by
      rw [hv1, hk]; linarith
    exact le_of_mul_le_mul_left this hE0
  · intro hα1 ρ μ h h0 hcost
    have hk := key ρ μ h h0
    rw [hcost, hv1] at hk
    have h1 := hXG ρ μ h h0
    have h2 := hY0 ρ μ h
    have hcl : c < 0 := by rw [hc]; linarith
    have h3 : c / G ≤ c * disc m.discount (fun t => μ t .s) := by
      rw [div_le_iff₀ hG0]; nlinarith
    have hYz : disc m.discount (fun t => μ t .a + μ t .i) = 0 := by
      have h4 : E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) ≤ 0 := by linarith
      have h5 : 0 < E * (1 - α) := mul_pos hE0 (by linarith)
      nlinarith
    have hXv : G * disc m.discount (fun t => μ t .s) = 1 := by
      have h6 : c * disc m.discount (fun t => μ t .s) = c / G := by
        rw [hYz, mul_zero, add_zero] at hk; linarith
      rw [eq_div_iff hG0.ne'] at h6
      have := mul_left_cancel₀ hcl.ne
        (by linarith : c * (disc m.discount (fun t => μ t .s) * G) = c * 1)
      linarith
    have hd := h.disc_mu_s_le.1
    rw [h0] at hd
    simp only [Pi.single_eq_same] at hd
    have hρμ : disc m.discount (fun t => ρ t .s - μ t .s) = 0 := by
      rw [disc_sub (h.integrableOn_rho measurable_const hB .s)
        (h.integrableOn_mu measurable_const hB .s)]
      have : E * (disc m.discount (fun t => ρ t .s) - disc m.discount (fun t => μ t .s)) = 0 := by
        rw [hG] at hXv; rw [hE]; linarith
      exact (mul_eq_zero.1 this).resolve_left hE0.ne'
    have hae := ae_eq_zero_of_disc_eq_zero
      (fun t ht => sub_nonneg.2 (h.activity_le t ht _))
      (integrableOn_disc_sub (h.integrableOn_rho measurable_const hB .s)
        (h.integrableOn_mu measurable_const hB .s)) hρμ
    filter_upwards [hae, hYae ρ μ h hYz] with t ht ht'
    exact ⟨by linarith, ht'⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m hβ le_rfl zero_le_one hpos
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    have hk := key ρ _ h h0
    rw [disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw]),
      disc_eq_zero_of_ae (Eventually.of_forall fun t => by simp [isolatingLaw])] at hk
    rw [eq_div_iff hE0.ne']
    linarith
  · intro ρ μ h h0
    have hk := key ρ μ h h0
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have hA : 0 ≤ c * disc m.discount (fun t => μ t .s) := mul_nonneg hc0 (hX0 ρ μ h)
    have hB' : 0 ≤ E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (mul_nonneg hE0.le (by linarith)) (hY0 ρ μ h)
    rw [div_le_iff₀ hE0]
    linarith [mul_comm (cost m (fun _ => α) ρ μ) E]
  · intro hα1 ρ μ h h0 hcost
    have hk := key ρ μ h h0
    have hEE : E * (m.baselineRate * phiBarA m / E) = m.baselineRate * phiBarA m := by
      field_simp
    rw [hcost, hEE] at hk
    have h1 := hX0 ρ μ h
    have h2 := hY0 ρ μ h
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have hA : 0 ≤ c * disc m.discount (fun t => μ t .s) := mul_nonneg hc0 h1
    have hB' : 0 ≤ E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (mul_nonneg hE0.le (by linarith)) h2
    have hYz : disc m.discount (fun t => μ t .a + μ t .i) = 0 := by
      have h5 : 0 < E * (1 - α) := mul_pos hE0 (by linarith)
      have : E * (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h5.ne'
    have hsae : α * E < m.rateSA * β * phiBarA m * m.discount →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = 0 := fun hlt =>
      ae_eq_zero_of_disc_eq_zero (fun t ht => h.activity_nonneg t ht _)
        (h.integrableOn_mu measurable_const hB .s)
        ((mul_eq_zero.1 (by linarith : c * disc m.discount (fun t => μ t .s) = 0)).resolve_left
          (by rw [hc]; linarith))
    by_cases hlt : α * E < m.rateSA * β * phiBarA m * m.discount
    · filter_upwards [hYae ρ μ h hYz, hsae hlt] with t ht hs
      exact ⟨ht.1, ht.2, fun _ => hs⟩
    · filter_upwards [hYae ρ μ h hYz] with t ht
      exact ⟨ht.1, ht.2, fun h' => absurd h' hlt⟩
  · intro heq ρ μ h h0 hae
    have hk := key ρ μ h h0
    have hc0 : c = 0 := by rw [hc]; linarith
    rw [hc0, zero_mul, add_zero,
      disc_eq_zero_of_ae (by filter_upwards [hae] with t ht; simp [ht.1, ht.2]), mul_zero,
      add_zero] at hk
    rw [eq_div_iff hE0.ne']
    linarith

/-! ### The fully observed mean-field equilibrium -/

/-- **Without infectious activity, being active when susceptible and isolating when infected is
optimal in the presymptomatic-spread mean-field game.** Let `m` be agent parameters with no
baseline infection, `η = 0`, let the infectious activity be `β_t = 0`, and let `α` be a measurable
activity reward with `0 ≤ α_t ≤ 1` for `t ≥ 0`. From every nonnegative initial weights `p₀`, the
stationary feedback law with activity `1` in `s` and `0` in every other state (`isolatingLaw 1`)
is optimal with some value (`IsOptimalFrom`), over all state–activity laws. This holds in
particular under the mean field of the isolating equilibrium of
`isolation_threshold_and_equilibrium` (item 6), whose reward `∑_θ p(θ) (ρ_0(s; θ) + ρ_t(r; θ))`
lies in `[0, 1]`.

Source: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
"Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1,
Proposition 2(1) (in the fully observed mean-field equilibrium, the optimal control of a single
agent is this stationary law), stated there for the equilibrium's reward; the statement for every
measurable reward in `[0, 1]` and every nonnegative initial weights is ours. -/
theorem isOptimalFrom_noInfection (m : AgentParams) (hη : m.baselineRate = 0)
    {α : ℝ → ℝ} (hα : Measurable α) (hα0 : ∀ t, 0 ≤ t → 0 ≤ α t) (hα1 : ∀ t, 0 ≤ t → α t ≤ 1)
    {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ v, IsOptimalFrom m (fun _ => 0) α (isolatingLaw 1) p₀ v := by
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t| ≤ 0 := fun _ _ => by simp
  have hA : ∀ t, 0 ≤ t → |α t| ≤ 1 := fun t ht => abs_le.2 ⟨by linarith [hα0 t ht], hα1 t ht⟩
  set V := phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
    p₀ .d * m.terminalCost .d with hV
  -- the susceptible weight is constant
  have hsconst : ∀ ρ μ, IsStateActivityLaw m (fun _ => 0) ρ μ → ρ 0 = p₀ →
      ∀ t, 0 ≤ t → ρ t .s = p₀ .s := by
    intro ρ μ h h0 t ht
    have := h.s_eq t ht
    simp only [hη, mul_zero, zero_mul, add_zero, intervalIntegral.integral_zero, sub_zero] at this
    rw [this, h0]
  have hint : IntegrableOn (fun t => Real.exp (-(m.discount * t)) * (-(α t * p₀ .s))) (Ioi 0) :=
    integrableOn_disc m.discount_pos (C := p₀ .s)
      ((hα.mul measurable_const).neg.aestronglyMeasurable) fun t ht => by
        rw [abs_neg, abs_mul, abs_of_nonneg (hp₀ .s)]
        exact mul_le_of_le_one_left (hp₀ .s) ((hA t ht))
  refine ⟨disc m.discount (fun t => -(α t * p₀ .s)) + V,
    isOptimalFrom_of (isFeedbackLaw_isolatingLaw zero_le_one le_rfl) ?_ ?_ ?_⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m le_rfl zero_le_one le_rfl hp₀
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    rw [h.cost_eq measurable_const hB hα hA, h0, hη, zero_mul, zero_mul, add_zero,
      disc_eq_zero_of_ae (f := fun t => (1 - α t) * (isolatingLaw 1 t .a * ρ t .a +
        isolatingLaw 1 t .i * ρ t .i)) (Eventually.of_forall fun t => by simp [isolatingLaw])]
    congr 1
    rw [add_zero]
    exact disc_congr fun t ht => by
      simp only [isolatingLaw, ↓reduceIte, mul_zero, zero_sub, one_mul, hsconst ρ _ h h0 t ht]
      ring
  · intro ρ μ h h0
    rw [h.cost_eq measurable_const hB hα hA, h0, hη, zero_mul, zero_mul, add_zero]
    have h1 : disc m.discount (fun t => -(α t * p₀ .s)) ≤
        disc m.discount (fun t => (m.rateSA * phiBarA m * (fun _ => (0 : ℝ)) t - α t) * μ t .s) :=
      disc_mono hint (h.integrableOn_disc_mu measurable_const hB .s
        (c := fun t => m.rateSA * phiBarA m * 0 - α t) (measurable_const.sub hα) (C := 1)
        (fun t ht => by simpa using hA t ht)) fun t ht => by
          have := h.activity_le t ht .s
          rw [hsconst ρ μ h h0 t ht] at this
          have := hα0 t ht
          have := h.activity_nonneg t ht .s
          simp only [mul_zero, zero_sub, neg_mul]
          nlinarith
    have h2 : 0 ≤ disc m.discount (fun t => (1 - α t) * (μ t .a + μ t .i)) :=
      disc_nonneg fun t ht => mul_nonneg (by linarith [hα1 t ht])
        (add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    linarith

-- With no infectious activity (`β = 0`) and a constant activity reward `α ≤ 1`: being active when
-- susceptible if `α ≥ 0` (isolating if `α < 0`) and isolating when infected is optimal from any
-- nonnegative initial weights.
private theorem isOptimalFrom_noInfection_const (m : AgentParams) {α : ℝ} (hα1 : α ≤ 1)
    {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ v, IsOptimalFrom m (fun _ => 0) (fun _ => α) (isolatingLaw (if 0 ≤ α then 1 else 0)) p₀
      v := by
  set c : ℝ := if 0 ≤ α then 1 else 0 with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; split_ifs <;> norm_num
  have hc1 : c ≤ 1 := by rw [hcdef]; split_ifs <;> norm_num
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t| ≤ 0 := fun _ _ => by simp
  set V := phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
    p₀ .d * m.terminalCost .d with hV
  -- `(γ + η) L[ρ(s)] = ρ₀(s)` for every law
  have hLs : ∀ ρ μ, IsStateActivityLaw m (fun _ => 0) ρ μ → ρ 0 = p₀ →
      (m.discount + m.baselineRate) * disc m.discount (fun t => ρ t .s) = p₀ .s := by
    intro ρ μ h h0
    have := h.disc_mu_s_le.1
    rw [h0] at this
    linarith
  have hkey : ∀ ρ μ, IsStateActivityLaw m (fun _ => 0) ρ μ → ρ 0 = p₀ →
      cost m (fun _ => α) ρ μ = -α * disc m.discount (fun t => μ t .s) +
        m.baselineRate * phiBarA m * disc m.discount (fun t => ρ t .s) +
        (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) + V := by
    intro ρ μ h h0
    rw [h.cost_eq_constReward measurable_const hB, h0]
    have e : disc m.discount (fun t => (m.rateSA * phiBarA m * 0 - α) * μ t .s) =
        -α * disc m.discount (fun t => μ t .s) := by
      rw [← disc_const_mul]; exact disc_congr fun t _ => by ring
    rw [e]
  have hE0 : 0 < m.discount + m.baselineRate := by
    have := m.discount_pos; have := m.baselineRate_nonneg; positivity
  refine ⟨-α * c * (p₀ .s / (m.discount + m.baselineRate)) +
      m.baselineRate * phiBarA m * (p₀ .s / (m.discount + m.baselineRate)) + V,
    isOptimalFrom_of (isFeedbackLaw_isolatingLaw hc0 hc1) ?_ ?_ ?_⟩
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_isolatingLaw m le_rfl hc0 hc1 hp₀
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    have hL := hLs ρ _ h h0
    have hLdiv : disc m.discount (fun t => ρ t .s) = p₀ .s / (m.discount + m.baselineRate) := by
      rw [eq_div_iff hE0.ne']; linarith
    rw [hkey ρ _ h h0, disc_eq_zero_of_ae (f := fun t => isolatingLaw c t .a * ρ t .a +
        isolatingLaw c t .i * ρ t .i) (Eventually.of_forall fun t => by simp [isolatingLaw]),
      show disc m.discount (fun t => isolatingLaw c t .s * ρ t .s) =
        c * disc m.discount (fun t => ρ t .s) from by
          rw [← disc_const_mul]; exact disc_congr fun t _ => by simp [isolatingLaw], hLdiv]
    ring
  · intro ρ μ h h0
    have hL := hLs ρ μ h h0
    have hLdiv : disc m.discount (fun t => ρ t .s) = p₀ .s / (m.discount + m.baselineRate) := by
      rw [eq_div_iff hE0.ne']; linarith
    rw [hkey ρ μ h h0, hLdiv]
    have hY : 0 ≤ (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (by linarith) (disc_nonneg fun t ht =>
        add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    have hX0 : 0 ≤ disc m.discount (fun t => μ t .s) :=
      disc_nonneg fun t ht => h.activity_nonneg t ht _
    have hXL : disc m.discount (fun t => μ t .s) ≤ p₀ .s / (m.discount + m.baselineRate) := by
      rw [← hLdiv]
      exact disc_mono (h.integrableOn_mu measurable_const hB .s)
        (h.integrableOn_rho measurable_const hB .s) fun t ht => h.activity_le t ht _
    have : -α * c * (p₀ .s / (m.discount + m.baselineRate)) ≤
        -α * disc m.discount (fun t => μ t .s) := by
      rw [hcdef]
      split_ifs with hα0
      · nlinarith
      · push Not at hα0
        nlinarith
    linarith

/-- **Equilibrium of the infectious activity for a given activity reward.** For a set `Θ` of
agent attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ`, an infectious-activity process `β` and an activity-reward process `α`: `β` is measurable
with `0 ≤ β_t ≤ 1` for `t ≥ 0`; `α` is measurable and bounded on `[0, ∞)`; for every `θ`, `ρ θ`
with the activity weights `ψ_t(x; θ) ρ_t(x; θ)` is a state–activity law under `β`; for `t ≥ 0`,
`β_t` is the `p`-weighted activity `β_t = ∑_θ p(θ) ∑_{x ∈ {a, i}} ψ_t(x; θ) ρ_t(x; θ)`, the sum
of a summable family (`HasSum`); and for every `θ`, `ψ θ` is optimal from the initial weights
`ρ θ 0` with some value (`IsOptimalFrom`) for `m θ`, `β` and `α`.

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (the space `M` of mean-field processes, for
`β`, and the best-response condition `U = Ψ(β, α)` of Definition 1, restricted to feedback laws in
Remark 2) and equation (1a) (the infectious activity `β`); Olmez et al., arXiv:2206.02222v1,
Section V (Definition 1, `Ξ(Ψ(β)) = β`, with a given constant reward `α`). -/
structure IsEquilibriumForReward {Θ : Type*} (prob : Θ → ℝ) (m : Θ → AgentParams)
    (ψ : Θ → ℝ → AgentState → ℝ) (ρ : Θ → ℝ → AgentState → ℝ) (β α : ℝ → ℝ) : Prop where
  /-- The infectious activity is measurable. -/
  beta_measurable : Measurable β
  /-- The infectious activity lies in `[0, 1]` for `t ≥ 0`. -/
  beta_mem : ∀ t, 0 ≤ t → 0 ≤ β t ∧ β t ≤ 1
  /-- The activity reward is measurable. -/
  alpha_measurable : Measurable α
  /-- The activity reward is bounded on `[0, ∞)`. -/
  alpha_bounded : ∃ C, ∀ t, 0 ≤ t → |α t| ≤ C
  /-- The population flow of each attribute. -/
  law : ∀ θ, IsStateActivityLaw (m θ) β (ρ θ) (fun t x => ψ θ t x * ρ θ t x)
  /-- The `p`-weighted activity of infectious agents. -/
  beta_eq : ∀ t, 0 ≤ t →
    HasSum (fun θ => prob θ * (ψ θ t .a * ρ θ t .a + ψ θ t .i * ρ θ t .i)) (β t)
  /-- Each attribute's feedback law is optimal from that attribute's initial weights. -/
  optimal : ∀ θ, ∃ v, IsOptimalFrom (m θ) β α (ψ θ) (ρ θ 0) v

/-- **Mean-field equilibrium of the presymptomatic-spread epidemic game.** For a set `Θ` of agent
attributes with weights `p θ`, agent parameters `m θ`, feedback laws `ψ θ`, state weights
`ρ θ` and mean-field processes `β`, `α`: an equilibrium of the infectious activity for the reward
`α` (`IsEquilibriumForReward`) in which, for `t ≥ 0`,
`α_t = ∑_θ p(θ) (ρ_t(r; θ) + ∑_{x ∈ {s, a, i}} ψ_t(x; θ) ρ_t(x; θ))`, the sum of a summable
family (`HasSum`).

Source: Olmez et al., arXiv:2111.10422v1, Section II.C (Definition 1: a fixed point
`Ξ(Ψ(β, α)) = (β, α)`, with `Ξ` given by (1)–(2), the population flows of `IsStateActivityLaw`
for `η = λ^{AR} = 0`, and restricted to feedback laws in Remark 2) and Section III.B (the
mean-field terms of feedback laws). -/
structure IsMeanFieldEquilibrium {Θ : Type*} (prob : Θ → ℝ) (m : Θ → AgentParams)
    (ψ : Θ → ℝ → AgentState → ℝ) (ρ : Θ → ℝ → AgentState → ℝ) (β α : ℝ → ℝ) : Prop
    extends IsEquilibriumForReward prob m ψ ρ β α where
  /-- The reward is the `p`-weighted activity of the population, the recovered counted as
  active. -/
  alpha_eq : ∀ t, 0 ≤ t → HasSum (fun θ => prob θ *
    (ρ θ t .r + (ψ θ t .s * ρ θ t .s + ψ θ t .a * ρ θ t .a + ψ θ t .i * ρ θ t .i))) (α t)

-- Proposition 2 of the first source: for countably many attributes with weights `p ≥ 0` of sum
-- `1`, no baseline infection and initial weights `ρ₀(·; θ) ≥ 0` summing to `1`, the isolating
-- equilibrium.
private theorem fully_observed_equilibrium {Θ : Type*} [Countable Θ] (prob : Θ → ℝ)
    (hprob : ∀ θ, 0 ≤ prob θ) (hsum : HasSum prob 1) (m : Θ → AgentParams)
    (hη : ∀ θ, (m θ).baselineRate = 0)
    (ρ₀ : Θ → AgentState → ℝ) (hρ₀ : ∀ θ x, 0 ≤ ρ₀ θ x) (hρ₀1 : ∀ θ, ∑ x, ρ₀ θ x = 1) :
    ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
      IsMeanFieldEquilibrium prob m (fun _ => isolatingLaw 1) ρ (fun _ => 0)
        (fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r)) ∧
      (∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ∧
        ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1) ∧
      ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s := by
  choose ρ hρ h0 hc using fun θ =>
    exists_law_isolatingLaw (m θ) le_rfl zero_le_one le_rfl (hρ₀ θ)
  have hB : ∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t| ≤ 0 := fun _ _ => by simp
  have hs : ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s := by
    intro θ t ht
    have := (hρ θ).s_eq t ht
    simp only [hη θ, mul_zero, zero_mul, add_zero, intervalIntegral.integral_zero,
      sub_zero] at this
    rw [this, h0]
  have hsr : ∀ θ t, 0 ≤ t → ρ₀ θ .s + ρ θ t .r ≤ 1 := by
    intro θ t ht
    have hsum' := (hρ θ).sum_eq measurable_const hB ht
    rw [h0, hρ₀1, sum_agentState] at hsum'
    have := (hρ θ).nonneg ht .a; have := (hρ θ).nonneg ht .i; have := (hρ θ).nonneg ht .d
    rw [← hs θ t ht]
    linarith
  have hαm : Measurable fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) :=
    Measurable.tsum fun θ => measurable_const.mul (measurable_const.add (hc θ .r).measurable)
  have hterm0 : ∀ θ t, 0 ≤ t → 0 ≤ prob θ * (ρ₀ θ .s + ρ θ t .r) := fun θ t ht =>
    mul_nonneg (hprob θ) (add_nonneg (hρ₀ θ .s) ((hρ θ).nonneg ht .r))
  have hterm1 : ∀ θ t, 0 ≤ t → prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ prob θ := fun θ t ht =>
    mul_le_of_le_one_right (hprob θ) (hsr θ t ht)
  have hα0 : ∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) := fun t ht =>
    tsum_nonneg fun θ => hterm0 θ t ht
  have hα1 : ∀ t, 0 ≤ t → ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1 := fun t ht => by
    rw [← hsum.tsum_eq]
    exact Summable.tsum_le_tsum (fun θ => hterm1 θ t ht)
      (Summable.of_nonneg_of_le (fun θ => hterm0 θ t ht) (fun θ => hterm1 θ t ht) hsum.summable)
      hsum.summable
  refine ⟨ρ, h0, ⟨⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩, hαm,
    ⟨1, fun t ht => abs_le.2 ⟨by linarith [hα0 t ht], hα1 t ht⟩⟩, hρ, ?_,
    fun θ => isOptimalFrom_noInfection (m θ) (hη θ) hαm hα0 hα1
      fun x => (hρ θ).nonneg le_rfl x⟩, ?_⟩,
    fun t ht => ⟨hα0 t ht, hα1 t ht⟩, hs⟩
  · intro t _
    simp [isolatingLaw]
  · intro t ht
    have hfun : (fun θ => prob θ * (ρ θ t .r + (isolatingLaw 1 t .s * ρ θ t .s +
        isolatingLaw 1 t .a * ρ θ t .a + isolatingLaw 1 t .i * ρ θ t .i))) =
        fun θ => prob θ * (ρ₀ θ .s + ρ θ t .r) := by
      funext θ
      simp only [isolatingLaw, ↓reduceIte, reduceCtorEq, one_mul, zero_mul, add_zero, hs θ t ht]
      ring
    rw [hfun]
    exact (Summable.of_nonneg_of_le (fun θ => hterm0 θ t ht) (fun θ => hterm1 θ t ht)
      hsum.summable).hasSum

-- Every equilibrium for a constant reward `α < 1` has `β = 0` almost everywhere on `(0, ∞)`.
private theorem IsEquilibriumForReward.ae_beta_eq_zero {Θ : Type*} [Countable Θ] {prob : Θ → ℝ}
    {m : Θ → AgentParams} {ψ ρ : Θ → ℝ → AgentState → ℝ} {β : ℝ → ℝ} {α : ℝ} (hα : α < 1)
    (h : IsEquilibriumForReward prob m ψ ρ β (fun _ => α)) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), β t = 0 := by
  have hβb : ∀ t, 0 ≤ t → |β t| ≤ 1 := fun t ht =>
    abs_le.2 ⟨by linarith [(h.beta_mem t ht).1], (h.beta_mem t ht).2⟩
  have hθ : ∀ θ, ∀ᵐ t ∂volume.restrict (Ioi 0),
      ψ θ t .a * ρ θ t .a = 0 ∧ ψ θ t .i * ρ θ t .i = 0 := by
    intro θ
    obtain ⟨v, hv⟩ := h.optimal θ
    have hcost := hv.2.2.1 (ρ θ) (h.law θ) rfl
    refine ae_isolate_of_isLeast h.beta_measurable hβb hα (h.law θ) rfl ?_
    rw [hcost]
    exact hv.2.2.2
  filter_upwards [ae_all_iff.2 hθ, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have hb := h.beta_eq t (le_of_lt ht0)
  rw [show (fun θ => prob θ * (ψ θ t .a * ρ θ t .a + ψ θ t .i * ρ θ t .i)) = fun _ => 0 from
    funext fun θ => by rw [(ht θ).1, (ht θ).2]; ring] at hb
  exact hb.unique hasSum_zero

-- `β = 0` is an equilibrium for a constant reward `α ≤ 1`, from any nonnegative initial weights.
private theorem exists_isEquilibriumForReward_zero {Θ : Type*} (prob : Θ → ℝ)
    (m : Θ → AgentParams) {α : ℝ} (hα : α ≤ 1) (ρ₀ : Θ → AgentState → ℝ)
    (hρ₀ : ∀ θ x, 0 ≤ ρ₀ θ x) :
    ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
      IsEquilibriumForReward prob m (fun _ => isolatingLaw (if 0 ≤ α then 1 else 0)) ρ
        (fun _ => 0) (fun _ => α) ∧
      ∀ θ (p₀ : AgentState → ℝ), (∀ x, 0 ≤ p₀ x) → ∃ v, IsOptimalFrom (m θ) (fun _ => 0)
        (fun _ => α) (isolatingLaw (if 0 ≤ α then 1 else 0)) p₀ v := by
  have hc0 : (0 : ℝ) ≤ if 0 ≤ α then 1 else 0 := by split_ifs <;> norm_num
  have hc1 : (if 0 ≤ α then 1 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  choose ρ hρ h0 _ using fun θ => exists_law_isolatingLaw (m θ) le_rfl hc0 hc1 (hρ₀ θ)
  refine ⟨ρ, h0, ⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩, measurable_const,
    ⟨|α|, fun _ _ => le_rfl⟩, hρ, fun t _ => ?_,
    fun θ => isOptimalFrom_noInfection_const (m θ) hα fun x => (hρ θ).nonneg le_rfl x⟩,
    fun θ p₀ hp₀ => isOptimalFrom_noInfection_const (m θ) hα hp₀⟩
  simp [isolatingLaw]

/-! ### The bounded solution of the HJB equation -/

-- The right-hand side `c + min 0 (b r (p - w) - α) + L w` of the shifted HJB equation.
private noncomputable def hjbRhs (c p α L : ℝ) (b : ℝ → ℝ) (r w : ℝ) : ℝ :=
  c + min 0 (b r * (p - w) - α) + L * w

private theorem hjbRhs_lipschitz {c p α L : ℝ} {b : ℝ → ℝ} {r : ℝ} (hb0 : 0 ≤ b r) (hbL : b r ≤ L)
    (w w' : ℝ) : |hjbRhs c p α L b r w - hjbRhs c p α L b r w'| ≤ L * |w - w'| := by
  unfold hjbRhs
  rcases le_total w w' with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    have h1 : min 0 (b r * (p - w') - α) ≤ min 0 (b r * (p - w) - α) :=
      min_le_min le_rfl (by nlinarith)
    have h2 : min 0 (b r * (p - w) - α) - b r * (w' - w) ≤ min 0 (b r * (p - w') - α) := by
      rcases le_total 0 (b r * (p - w') - α) with h3 | h3
      · rw [min_eq_left h3]
        have : min 0 (b r * (p - w) - α) ≤ 0 := min_le_left _ _
        nlinarith
      · rw [min_eq_right h3]
        have : min 0 (b r * (p - w) - α) ≤ b r * (p - w) - α := min_le_right _ _
        nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    have h1 : min 0 (b r * (p - w) - α) ≤ min 0 (b r * (p - w') - α) :=
      min_le_min le_rfl (by nlinarith)
    have h2 : min 0 (b r * (p - w') - α) - b r * (w - w') ≤ min 0 (b r * (p - w) - α) := by
      rcases le_total 0 (b r * (p - w) - α) with h3 | h3
      · rw [min_eq_left h3]
        have : min 0 (b r * (p - w') - α) ≤ 0 := min_le_left _ _
        nlinarith
      · rw [min_eq_right h3]
        have : min 0 (b r * (p - w') - α) ≤ b r * (p - w') - α := min_le_right _ _
        nlinarith
    rw [abs_le]
    constructor <;> nlinarith

private theorem abs_hjbRhs_le {c p α L : ℝ} {b : ℝ → ℝ} {r : ℝ} (hb0 : 0 ≤ b r) (hbL : b r ≤ L)
    (w : ℝ) : |hjbRhs c p α L b r w| ≤ |c| + L * (|p| + |w|) + |α| + L * |w| := by
  unfold hjbRhs
  have hL : 0 ≤ L := hb0.trans hbL
  have hm : |min 0 (b r * (p - w) - α)| ≤ L * (|p| + |w|) + |α| := by
    have : |b r * (p - w) - α| ≤ L * (|p| + |w|) + |α| := by
      calc |b r * (p - w) - α| ≤ |b r * (p - w)| + |α| := abs_sub _ _
        _ = |b r| * |p - w| + |α| := by rw [abs_mul]
        _ ≤ L * (|p| + |w|) + |α| := by
          gcongr
          · rw [abs_of_nonneg hb0]; exact hbL
          · exact abs_sub _ _
    rcases le_total 0 (b r * (p - w) - α) with h | h
    · rw [min_eq_left h, abs_zero]; positivity
    · rw [min_eq_right h]; exact this
  calc |c + min 0 (b r * (p - w) - α) + L * w|
      ≤ |c| + |min 0 (b r * (p - w) - α)| + |L * w| := abs_add_three _ _ _
    _ ≤ |c| + (L * (|p| + |w|) + |α|) + L * |w| := by
      rw [abs_mul, abs_of_nonneg hL]; gcongr
    _ = _ := by ring

private theorem integral_exp_shift {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ∫ r in Ioi t, Real.exp (-(k * (r - t))) = 1 / k := by
  have h : ∀ r, Real.exp (-(k * (r - t))) = Real.exp (k * t) * Real.exp ((-k) * r) := by
    intro r; rw [← Real.exp_add]; ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [neg_mul] at this
  field_simp
  linarith

private theorem integrableOn_exp_shift {k : ℝ} (hk : 0 < k) (t : ℝ) :
    IntegrableOn (fun r => Real.exp (-(k * (r - t)))) (Ioi t) := by
  have h : ∀ r, Real.exp (-(k * (r - t))) = Real.exp (k * t) * Real.exp (-k * r) := by
    intro r; rw [← Real.exp_add]; ring_nf
  simp_rw [h]
  exact (exp_neg_integrableOn_Ioi t hk).const_mul _

section Op

variable {c p α L k : ℝ} {b : ℝ → ℝ}

-- The fixed-point operator of the shifted HJB equation.
private noncomputable def hjbOp (c p α L k : ℝ) (b : ℝ → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi t, Real.exp (-(k * (r - t))) * hjbRhs c p α L b r (w r)

private theorem measurable_hjbRhs (hb : Measurable b) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable fun r => hjbRhs c p α L b r (w r) := by
  unfold hjbRhs
  fun_prop

-- For `k > 0` and a measurable bounded `g`: `∫_{(t,∞)} e^{-k (r - t)} g r dr` equals
-- `exp (k t) (A - ∫₀ᵗ exp (-k r) g r)`, with `A` its value at `t = 0`.
private theorem hjbOp_eq (hk : 0 < k) {g : ℝ → ℝ} (hgm : Measurable g) {M : ℝ}
    (hgb : ∀ r, |g r| ≤ M) (t : ℝ) :
    ∫ r in Ioi t, Real.exp (-(k * (r - t))) * g r =
      Real.exp (k * t) * ((∫ r in Ioi 0, Real.exp (-k * r) * g r) -
        ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * g r) := by
  have hint : ∀ a, IntegrableOn (fun r => Real.exp (-k * r) * g r) (Ioi a) := by
    intro a
    refine Integrable.mul_bdd (exp_neg_integrableOn_Ioi a hk) hgm.aestronglyMeasurable
      (c := M) (Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using hgb r)
  have h1 : ∫ r in Ioi t, Real.exp (-(k * (r - t))) * g r =
      Real.exp (k * t) * ∫ r in Ioi t, Real.exp (-k * r) * g r := by
    rw [← integral_const_mul]
    congr 1; ext r
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [h1, ← intervalIntegral.integral_interval_add_Ioi (hint 0) (hint t)]
  ring

end Op

section Contraction

variable {c p α L k : ℝ} {b : ℝ → ℝ}

private theorem abs_integral_exp_shift_mul_le (hk : 0 < k) {g : ℝ → ℝ} {M : ℝ}
    (hgb : ∀ r, |g r| ≤ M) (t : ℝ) :
    |∫ r in Ioi t, Real.exp (-(k * (r - t))) * g r| ≤ M / k := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgb 0)
  calc |∫ r in Ioi t, Real.exp (-(k * (r - t))) * g r|
      ≤ ∫ r in Ioi t, Real.exp (-(k * (r - t))) * M := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrableOn_exp_shift hk t).mul_const M)
          (Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hgb r) (Real.exp_pos _).le
    _ = M / k := by rw [integral_mul_const, integral_exp_shift hk]; ring

variable (c p α L k b) in
-- A bound of the integrand for a bounded continuous `w`, when `0 ≤ b ≤ L`.
private noncomputable def hjbBound (w : ℝ →ᵇ ℝ) : ℝ := |c| + L * (|p| + ‖w‖) + |α| + L * ‖w‖

private theorem abs_hjbRhs_le_bound (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L) (w : ℝ →ᵇ ℝ) (r : ℝ) :
    |hjbRhs c p α L b r (w r)| ≤ hjbBound c p α L w := by
  have hL : 0 ≤ L := (hb0 0).trans (hbL 0)
  have hw : |w r| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact w.norm_coe_le_norm r
  refine (abs_hjbRhs_le (hb0 r) (hbL r) (w r)).trans ?_
  unfold hjbBound
  gcongr

private theorem continuous_hjbOp (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L)
    (hk : 0 < k) (w : ℝ →ᵇ ℝ) : Continuous (hjbOp c p α L k b w) := by
  have hgm := measurable_hjbRhs (c := c) (p := p) (α := α) (L := L) hb w.continuous.measurable
  have hgb := abs_hjbRhs_le_bound (c := c) (p := p) (α := α) hb0 hbL w
  have heq : hjbOp c p α L k b w = fun t => Real.exp (k * t) *
      ((∫ r in Ioi 0, Real.exp (-k * r) * hjbRhs c p α L b r (w r)) -
        ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * hjbRhs c p α L b r (w r)) := by
    funext t; exact hjbOp_eq hk hgm hgb t
  rw [heq]
  have hii : ∀ a b' : ℝ, IntervalIntegrable
      (fun r => Real.exp (-k * r) * hjbRhs c p α L b r (w r)) volume a b' := by
    intro a b'
    refine IntervalIntegrable.mono_fun' (g := fun r => Real.exp (-k * r) * hjbBound c p α L w)
      ((by fun_prop : Continuous fun r => Real.exp (-k * r) * hjbBound c p α L w).intervalIntegrable
        a b') ((by fun_prop : Measurable fun r => Real.exp (-k * r)).mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hgb r) (Real.exp_pos _).le
  exact (by fun_prop : Continuous fun t => Real.exp (k * t)).mul
    (continuous_const.sub (intervalIntegral.continuous_primitive hii 0))

variable (c p α L k b) in
-- The operator on bounded continuous functions.
private noncomputable def hjbOpBCF (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L)
    (hk : 0 < k) (w : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (hjbOp c p α L k b w)
    (continuous_hjbOp hb hb0 hbL hk w) (hjbBound c p α L w / k) fun t => by
      rw [Real.norm_eq_abs]
      exact abs_integral_exp_shift_mul_le hk (abs_hjbRhs_le_bound hb0 hbL w) t

private theorem hjbOpBCF_apply (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L)
    (hk : 0 < k) (w : ℝ →ᵇ ℝ) (t : ℝ) :
    hjbOpBCF c p α L k b hb hb0 hbL hk w t = hjbOp c p α L k b w t := rfl

private theorem dist_hjbOpBCF_le (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L)
    (hk : 0 < k) (w w' : ℝ →ᵇ ℝ) :
    dist (hjbOpBCF c p α L k b hb hb0 hbL hk w) (hjbOpBCF c p α L k b hb hb0 hbL hk w') ≤
      L / k * dist w w' := by
  have hL : 0 ≤ L := (hb0 0).trans (hbL 0)
  have hd : 0 ≤ dist w w' := dist_nonneg
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  rw [hjbOpBCF_apply, hjbOpBCF_apply, Real.dist_eq]
  unfold hjbOp
  have hi : ∀ v : ℝ →ᵇ ℝ, IntegrableOn
      (fun r => Real.exp (-(k * (r - t))) * hjbRhs c p α L b r (v r)) (Ioi t) := fun v =>
    Integrable.mul_bdd (integrableOn_exp_shift hk t)
      (measurable_hjbRhs hb v.continuous.measurable).aestronglyMeasurable
      (c := hjbBound c p α L v) (Eventually.of_forall fun r => by
        simpa [Real.norm_eq_abs] using abs_hjbRhs_le_bound hb0 hbL v r)
  rw [← integral_sub (hi w) (hi w')]
  have key := abs_integral_exp_shift_mul_le hk (g := (fun r => hjbRhs c p α L b r (w r)) -
    fun r => hjbRhs c p α L b r (w' r)) (M := L * dist w w') (fun r => by
    refine (hjbRhs_lipschitz (hb0 r) (hbL r) (w r) (w' r)).trans ?_
    exact mul_le_mul_of_nonneg_left (by
      rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist r) hL) t
  have heq : (fun r => Real.exp (-(k * (r - t))) * hjbRhs c p α L b r (w r) -
      Real.exp (-(k * (r - t))) * hjbRhs c p α L b r (w' r)) =
      fun r => Real.exp (-(k * (r - t))) * ((fun r => hjbRhs c p α L b r (w r)) -
        fun r => hjbRhs c p α L b r (w' r)) r := by
    funext r; simp only [Pi.sub_apply]; ring
  rw [heq]
  calc _ ≤ L * dist w w' / k := key
    _ = L / k * dist w w' := by ring

private theorem contractingWith_hjbOpBCF (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r)
    (hbL : ∀ r, b r ≤ L) (hk : L < k) :
    ContractingWith ⟨L / k, div_nonneg ((hb0 0).trans (hbL 0))
        (((hb0 0).trans (hbL 0)).trans hk.le)⟩
      (hjbOpBCF c p α L k b hb hb0 hbL (((hb0 0).trans (hbL 0)).trans_lt hk)) := by
  have hL : 0 ≤ L := (hb0 0).trans (hbL 0)
  have hk0 : 0 < k := hL.trans_lt hk
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
  · change L / k < 1
    rw [div_lt_one hk0]; exact hk
  · exact dist_hjbOpBCF_le hb hb0 hbL hk0 w w'

end Contraction

section Solution

variable {c p α L k : ℝ} {b : ℝ → ℝ}

-- For a measurable `0 ≤ b ≤ L` and `k > 0`, a solution of the fixed-point equation solves the HJB
-- equation almost everywhere.
private theorem ae_hasDerivAt_of_fixed (hb : Measurable b) (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L)
    (hk : 0 < k) (w : ℝ →ᵇ ℝ) (hw : ∀ t, w t = hjbOp c p α L k b w t) :
    ∀ᵐ t, HasDerivAt w (k * w t - hjbRhs c p α L b t (w t)) t := by
  set g : ℝ → ℝ := fun r => hjbRhs c p α L b r (w r) with hg
  have hgm : Measurable g := measurable_hjbRhs hb w.continuous.measurable
  have hgb := abs_hjbRhs_le_bound (c := c) (p := p) (α := α) hb0 hbL w
  set A := ∫ r in Ioi 0, Real.exp (-k * r) * g r
  have hweq : (w : ℝ → ℝ) = fun t => Real.exp (k * t) *
      (A - ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * g r) := by
    funext t; rw [hw t]; exact hjbOp_eq hk hgm hgb t
  have hloc : LocallyIntegrable (fun r => Real.exp (-k * r) * g r) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact Integrable.mul_bdd
      ((by fun_prop : Continuous fun r => Real.exp (-k * r)).continuousOn.integrableOn_compact hK)
      hgm.aestronglyMeasurable (c := hjbBound c p α L w)
      (Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using hgb r)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
  have h1 : HasDerivAt (fun t => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul k).exp
  have h2 := h1.mul ((ht 0).const_sub A)
  have hwt : w t = Real.exp (k * t) * (A - ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * g r) :=
    congrFun hweq t
  have h3 : HasDerivAt (fun t => Real.exp (k * t) *
      (A - ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * g r)) (k * w t - g t) t := by
    convert h2 using 1
    have : Real.exp (k * t) * (Real.exp (-k * t) * g t) = g t := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [hwt]
    linear_combination this
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun x => congrFun hweq x)

end Solution

-- For a measurable `0 ≤ b ≤ L` and `k > 0`, a solution of the fixed-point equation is in
-- integral form: `w T = w 0 + ∫₀ᵀ (k w - g)`.
private theorem integral_form_of_fixed {c p α L k : ℝ} {b : ℝ → ℝ} (hb : Measurable b)
    (hb0 : ∀ r, 0 ≤ b r) (hbL : ∀ r, b r ≤ L) (hk : 0 < k) (w : ℝ →ᵇ ℝ)
    (hw : ∀ t, w t = hjbOp c p α L k b w t) (T : ℝ) :
    w T = w 0 + ∫ r in (0 : ℝ)..T, (k * w r - hjbRhs c p α L b r (w r)) := by
  set g : ℝ → ℝ := fun r => hjbRhs c p α L b r (w r) with hg
  have hgm : Measurable g := measurable_hjbRhs hb w.continuous.measurable
  have hgb := abs_hjbRhs_le_bound (c := c) (p := p) (α := α) hb0 hbL w
  set A := ∫ r in Ioi 0, Real.exp (-k * r) * g r
  have hwt : ∀ t, w t = Real.exp (k * t) * (A - ∫ r in (0 : ℝ)..t, Real.exp (-k * r) * g r) :=
    fun t => (hw t).trans (hjbOp_eq hk hgm hgb t)
  have hii : ∀ t, IntervalIntegrable (fun r => -(Real.exp (-k * r) * g r)) volume 0 t := by
    intro t
    refine (IntervalIntegrable.mono_fun' (g := fun r => Real.exp (-k * r) * hjbBound c p α L w)
      ((by fun_prop : Continuous fun r => Real.exp (-k * r) * hjbBound c p α L w).intervalIntegrable
        0 t) ((by fun_prop : Measurable fun r => Real.exp (-k * r)).mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)).neg
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hgb r) (Real.exp_pos _).le
  have hE : ∀ x, Real.exp (k * x) = 1 + ∫ r in (0 : ℝ)..x, k * Real.exp (k * r) := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Real.exp (k * r))
      (fun r _ => by simpa [mul_comm] using ((hasDerivAt_id r).const_mul k).exp)
      ((by fun_prop : Continuous fun r => k * Real.exp (k * r)).intervalIntegrable 0 x)]
    simp
  have hJ : ∀ x, A - ∫ r in (0 : ℝ)..x, Real.exp (-k * r) * g r =
      A + ∫ r in (0 : ℝ)..x, -(Real.exp (-k * r) * g r) := by
    intro x; rw [intervalIntegral.integral_neg]; ring
  have hw0 : w 0 = A := by rw [hwt 0]; simp
  rw [hwt T, hJ, hE T, MathlibExt.Analysis.ODE.Caratheodory.add_integral_mul_add_integral _ _
    ((by fun_prop : Continuous fun r => k * Real.exp (k * r)).intervalIntegrable 0 T) (hii T),
    one_mul, hw0]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [show hjbRhs c p α L b r (w r) = g r from rfl, ← hE r, ← hJ r, hwt r]
  have : Real.exp (k * r) * Real.exp (-k * r) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  linear_combination -(g r) * this

/-! ### Laws of time-varying feedback laws -/

-- The feedback law with activity `u t` for a susceptible and isolation otherwise.
def susceptibleFeedback (u : ℝ → ℝ) : ℝ → AgentState → ℝ := fun t x => if x = .s then u t else 0

-- The stationary feedback law `isolatingLaw c` is the susceptible feedback law with constant
-- activity `c`.
theorem isolatingLaw_eq_susceptibleFeedback (c : ℝ) :
    isolatingLaw c = susceptibleFeedback (fun _ => c) := rfl

theorem isFeedbackLaw_susceptibleFeedback {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ t, 0 ≤ u t)
    (hu1 : ∀ t, u t ≤ 1) : IsFeedbackLaw (susceptibleFeedback u) where
  measurable x := by
    unfold susceptibleFeedback
    split_ifs
    · exact hu
    · exact measurable_const
  nonneg t x := by unfold susceptibleFeedback; split_ifs <;> simp [hu0 t]
  le_one t x := by unfold susceptibleFeedback; split_ifs <;> simp [hu1 t]

-- The state weights of a susceptible feedback law, solved explicitly.
private noncomputable def feedbackWeights (m : AgentParams) (β u : ℝ → ℝ) (p₀ : AgentState → ℝ)
    (t : ℝ) : AgentState → ℝ :=
  let h : ℝ → ℝ := fun r => m.baselineRate + m.rateSA * β r * u r
  let S : ℝ → ℝ := fun r => p₀ .s * Real.exp (-∫ q in (0 : ℝ)..r, h q)
  let A : ℝ → ℝ := relaxation (m.rateAI + m.rateAR) (fun q => h q * S q) (p₀ .a)
  let I : ℝ → ℝ := relaxation (m.rateIR + m.rateID) (fun q => m.rateAI * A q) (p₀ .i)
  fun x => match x with
    | .s => S t
    | .a => A t
    | .i => I t
    | .r => p₀ .r + ∫ q in (0 : ℝ)..t, (m.rateAR * A q + m.rateIR * I q)
    | .d => p₀ .d + ∫ q in (0 : ℝ)..t, m.rateID * I q

-- Under a measurable `0 ≤ β ≤ 1`, a susceptible feedback law with a measurable activity in
-- `[0, 1]` has a state–activity law from any nonnegative initial weights, with continuous state
-- weights.
theorem exists_law_susceptibleFeedback (m : AgentParams) {β u : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hu : Measurable u) (hu0 : ∀ t, 0 ≤ u t)
    (hu1 : ∀ t, u t ≤ 1) {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ ρ, IsStateActivityLaw m β ρ (fun t x => susceptibleFeedback u t x * ρ t x) ∧ ρ 0 = p₀ ∧
      ∀ x, Continuous fun t => ρ t x := by
  set h : ℝ → ℝ := fun r => m.baselineRate + m.rateSA * β r * u r with hh
  have hη := m.baselineRate_nonneg
  have hSA := m.rateSA_nonneg
  have hhm : Measurable h := by rw [hh]; fun_prop
  have hh0 : ∀ r, 0 ≤ h r := fun r => add_nonneg hη (mul_nonneg (mul_nonneg hSA (hβ0 r)) (hu0 r))
  have hhb : ∀ r, |h r| ≤ m.baselineRate + m.rateSA := fun r => by
    rw [abs_of_nonneg (hh0 r)]
    have : β r * u r ≤ 1 := by nlinarith [hβ0 r, hβ1 r, hu0 r, hu1 r]
    nlinarith [mul_nonneg (hβ0 r) (hu0 r)]
  -- bounded measurable functions are interval integrable
  have hbdd : ∀ {g : ℝ → ℝ}, Measurable g → (∀ r, |g r| ≤ m.baselineRate + m.rateSA) →
      ∀ a b, IntervalIntegrable g volume a b := fun {g} hg hgb a b =>
    IntervalIntegrable.mono_fun' (g := fun _ => m.baselineRate + m.rateSA)
      (intervalIntegrable_const) hg.aestronglyMeasurable
      (Eventually.of_forall fun r => by dsimp only; rw [Real.norm_eq_abs]; exact hgb r)
  have hhi : ∀ a b, IntervalIntegrable h volume a b := hbdd hhm hhb
  set S : ℝ → ℝ := fun r => p₀ .s * Real.exp (-∫ q in (0 : ℝ)..r, h q) with hS
  have hSc : Continuous S := by
    rw [hS]; exact continuous_const.mul
      (Real.continuous_exp.comp (intervalIntegral.continuous_primitive hhi 0).neg)
  have hS0 : ∀ r, 0 ≤ S r := fun r => mul_nonneg (hp₀ _) (Real.exp_pos _).le
  have hfi : ∀ a b, IntervalIntegrable (fun r => h r * S r) volume a b := fun a b =>
    (hhi a b).mul_continuousOn hSc.continuousOn
  set A : ℝ → ℝ := relaxation (m.rateAI + m.rateAR) (fun q => h q * S q) (p₀ .a) with hA
  have hAc : Continuous A := continuous_relaxation _ hfi
  have hA0 : ∀ r, 0 ≤ r → 0 ≤ A r := fun r hr => by
    simp only [hA, relaxation]
    exact add_nonneg (mul_nonneg (hp₀ _) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg hr fun q _ =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hh0 q) (hS0 q)))
  set I : ℝ → ℝ := relaxation (m.rateIR + m.rateID) (fun q => m.rateAI * A q) (p₀ .i) with hI
  have hIc : Continuous I :=
    continuous_relaxation _ fun a b => (continuous_const.mul hAc).intervalIntegrable a b
  have hI0 : ∀ r, 0 ≤ r → 0 ≤ I r := fun r hr => by
    simp only [hI, relaxation]
    exact add_nonneg (mul_nonneg (hp₀ _) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg hr fun q hq =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg m.rateAI_nonneg (hA0 q hq.1)))
  have hρ : ∀ t, feedbackWeights m β u p₀ t = fun x => match x with
      | .s => S t
      | .a => A t
      | .i => I t
      | .r => p₀ .r + ∫ q in (0 : ℝ)..t, (m.rateAR * A q + m.rateIR * I q)
      | .d => p₀ .d + ∫ q in (0 : ℝ)..t, m.rateID * I q := fun t => rfl
  have hcont : ∀ x, Continuous fun t => feedbackWeights m β u p₀ t x := by
    intro x
    cases x
    · exact hSc
    · exact hAc
    · exact hIc
    · exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b =>
        ((continuous_const.mul hAc).add (continuous_const.mul hIc)).intervalIntegrable a b) 0)
    · exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b =>
        (continuous_const.mul hIc).intervalIntegrable a b) 0)
  have hnn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ feedbackWeights m β u p₀ t x := by
    intro t ht x
    cases x
    · exact hS0 t
    · exact hA0 t ht
    · exact hI0 t ht
    · exact add_nonneg (hp₀ _) (intervalIntegral.integral_nonneg ht fun q hq =>
        add_nonneg (mul_nonneg m.rateAR_nonneg (hA0 q hq.1))
          (mul_nonneg m.rateIR_nonneg (hI0 q hq.1)))
    · exact add_nonneg (hp₀ _) (intervalIntegral.integral_nonneg ht fun q hq =>
        mul_nonneg m.rateID_nonneg (hI0 q hq.1))
  have h0 : ∀ x, feedbackWeights m β u p₀ 0 x = p₀ x := by
    intro x
    cases x <;> simp [hρ, hS, hA, hI, relaxation]
  have hfb : ∀ t x, susceptibleFeedback u t x * feedbackWeights m β u p₀ t x =
      if x = .s then u t * S t else 0 := by
    intro t x; cases x <;> simp [susceptibleFeedback, hρ]
  refine ⟨feedbackWeights m β u p₀, ⟨fun x => (hcont x).continuousOn, fun x => ?_,
    fun t ht x => ?_, fun t ht x => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩, ?_, hcont⟩
  · exact ((isFeedbackLaw_susceptibleFeedback hu hu0 hu1).measurable x).mul (hcont x).measurable
  · exact mul_nonneg ((isFeedbackLaw_susceptibleFeedback hu hu0 hu1).nonneg t x) (hnn t ht x)
  · exact mul_le_of_le_one_left (hnn t ht x)
      ((isFeedbackLaw_susceptibleFeedback hu hu0 hu1).le_one t x)
  · -- the susceptible equation
    have key : ∫ τ in (0 : ℝ)..t, h τ * Real.exp (-∫ q in (0 : ℝ)..τ, h q) =
        1 - Real.exp (-∫ q in (0 : ℝ)..t, h q) := by
      linarith [ProbabilityTheory.exp_neg_integral_eq_one_sub_integral (hhi 0 t)]
    simp only [hfb, ↓reduceIte, h0]
    change S t = p₀ .s - ∫ τ in (0 : ℝ)..t, (m.baselineRate * S τ + m.rateSA * β τ * (u τ * S τ))
    have : (fun τ => m.baselineRate * S τ + m.rateSA * β τ * (u τ * S τ)) =
        fun τ => p₀ .s * (h τ * Real.exp (-∫ q in (0 : ℝ)..τ, h q)) := by
      funext τ; simp only [hS, hh]; ring
    rw [this, intervalIntegral.integral_const_mul, key]
    simp only [hS]
    ring
  · -- the equation of the infectious state without symptoms
    simp only [hfb, ↓reduceIte, h0]
    change A t = p₀ .a + ∫ τ in (0 : ℝ)..t, (m.baselineRate * S τ + m.rateSA * β τ * (u τ * S τ) -
      (m.rateAI + m.rateAR) * A τ)
    rw [hA, relaxation_eq_add_integral _ ht (hfi 0 t)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hh]
    ring
  · -- the symptomatic equation
    rw [h0]
    change I t = p₀ .i + ∫ τ in (0 : ℝ)..t, (m.rateAI * A τ - (m.rateIR + m.rateID) * I τ)
    rw [hI, relaxation_eq_add_integral (P := fun q => m.rateAI * A q) _ ht
      ((continuous_const.mul hAc).intervalIntegrable 0 t)]
  · simp only [hρ, intervalIntegral.integral_same, add_zero]
  · simp only [hρ, intervalIntegral.integral_same, add_zero]
  · exact funext h0

/-! ### Verification against the HJB solution -/

-- The HJB fixed-point equation of a susceptible agent under the infectious activity `β` and the
-- constant reward `α`, with `L = λ^{SA}` and `k = γ + η + L`:
-- `w t = ∫_{(t,∞)} e^{-k (r - t)} (η φ̄(a) + min 0 (L β r (φ̄(a) - w r) - α) + L w r) dr`.
private def IsHJBSolution (m : AgentParams) (β : ℝ → ℝ) (α : ℝ) (w : ℝ →ᵇ ℝ) : Prop :=
  ∀ t, w t = hjbOp (m.baselineRate * phiBarA m) (phiBarA m) α m.rateSA
    (m.discount + m.baselineRate + m.rateSA) (fun r => m.rateSA * β r) w t

-- Under a measurable `0 ≤ β ≤ 1`, the cost of a susceptible agent's part of a law, measured
-- against an HJB solution.
private theorem IsStateActivityLaw.susceptible_eq {m : AgentParams} {β : ℝ → ℝ} {α : ℝ}
    (hβ : Measurable β) (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1)
    {ρ μ : ℝ → AgentState → ℝ} (h : IsStateActivityLaw m β ρ μ) {w : ℝ →ᵇ ℝ}
    (hw : IsHJBSolution m β α w) :
    disc m.discount (fun t => (m.rateSA * phiBarA m * β t - α) * μ t .s) +
        m.baselineRate * phiBarA m * disc m.discount (fun t => ρ t .s) =
      w 0 * ρ 0 .s + disc m.discount (fun t =>
        (m.rateSA * β t * (phiBarA m - w t) - α) * μ t .s -
          min 0 (m.rateSA * β t * (phiBarA m - w t) - α) * ρ t .s) := by
  set lsa := m.rateSA with hlsa
  set η := m.baselineRate with hη
  set γ := m.discount with hγ
  set p := phiBarA m with hp
  set b : ℝ → ℝ := fun r => lsa * β r with hbdef
  set k := γ + η + lsa with hk
  have hl0 : 0 ≤ lsa := m.rateSA_nonneg
  have hη0 : 0 ≤ η := m.baselineRate_nonneg
  have hγ0 : 0 < γ := m.discount_pos
  have hbm : Measurable b := measurable_const.mul hβ
  have hb0 : ∀ r, 0 ≤ b r := fun r => mul_nonneg hl0 (hβ0 r)
  have hbL : ∀ r, b r ≤ lsa := fun r => mul_le_of_le_one_right hl0 (hβ1 r)
  have hk0 : 0 < k := by positivity
  have hβb : ∀ t, 0 ≤ t → |β t| ≤ 1 := fun t _ => abs_le.2 ⟨by linarith [hβ0 t], hβ1 t⟩
  set g : ℝ → ℝ := fun r => hjbRhs (η * p) p α lsa b r (w r) with hg
  have hgm : Measurable g := measurable_hjbRhs hbm w.continuous.measurable
  have hgb := abs_hjbRhs_le_bound (c := η * p) (p := p) (α := α) hb0 hbL w
  have hwn : ∀ r, |w r| ≤ ‖w‖ := fun r => by rw [← Real.norm_eq_abs]; exact w.norm_coe_le_norm r
  -- integral forms of `w` and `ρ(s)`
  have hwT : ∀ T, 0 ≤ T → w T = w 0 + ∫ r in (0 : ℝ)..T, (k * w r - g r) :=
    fun T hT => integral_form_of_fixed hbm hb0 hbL hk0 w hw T
  have hsT : ∀ T, 0 ≤ T → ρ T .s = ρ 0 .s +
      ∫ r in (0 : ℝ)..T, -(η * ρ r .s + lsa * β r * μ r .s) := by
    intro T hT
    rw [h.s_eq T hT, intervalIntegral.integral_neg]
    ring
  have hFi : ∀ T, IntervalIntegrable (fun r => k * w r - g r) volume 0 T := fun T =>
    ((continuous_const.mul w.continuous).intervalIntegrable 0 T).sub
      (IntervalIntegrable.mono_fun' (g := fun _ => hjbBound (η * p) p α lsa w)
        intervalIntegrable_const hgm.aestronglyMeasurable
        (Eventually.of_forall fun r => by dsimp only; rw [Real.norm_eq_abs]; exact hgb r))
  set z : ℝ → ℝ := fun r => (k * w r - g r) * ρ r .s +
    w r * -(η * ρ r .s + lsa * β r * μ r .s) with hz
  have hy : ∀ T, 0 ≤ T → w T * ρ T .s = w 0 * ρ 0 .s + ∫ r in (0 : ℝ)..T, z r := by
    intro T hT
    have hGi : IntervalIntegrable (fun r => -(η * ρ r .s + lsa * β r * μ r .s)) volume 0 T :=
      (h.intervalIntegrable_flux hβ hβb hT).neg
    rw [hwT T hT, hsT T hT,
      MathlibExt.Analysis.ODE.Caratheodory.add_integral_mul_add_integral _ _ (hFi T) hGi]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hT] at hr
    simp only [hz]
    rw [← hsT r hr.1, ← hwT r hr.1]
  -- integrability
  have i1 := h.integrableOn_disc_mu hβ hβb .s (c := fun t => lsa * p * β t - α)
    ((measurable_const.mul hβ).sub measurable_const) (C := |lsa * p| + |α|) fun t ht => by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hβb t ht)
  have i2 := integrableOn_disc_const_mul (η * p) (h.integrableOn_rho hβ hβb .s)
  have i3 := integrableOn_disc_const_mul γ (h.integrableOn_disc_rho hβ hβb .s (c := fun t => w t)
    w.continuous.measurable (C := ‖w‖) fun t _ => hwn t)
  have iz1 := h.integrableOn_disc_rho hβ hβb .s (c := fun t => k * w t - g t)
    ((measurable_const.mul w.continuous.measurable).sub hgm)
    (C := k * ‖w‖ + hjbBound (η * p) p α lsa w) fun t _ => by
      refine (abs_sub _ _).trans (add_le_add ?_ (hgb t))
      rw [abs_mul, abs_of_pos hk0]; exact mul_le_mul_of_nonneg_left (hwn t) hk0.le
  have iz2 := h.integrableOn_disc_rho hβ hβb .s (c := fun t => -(w t * η))
    (w.continuous.measurable.mul measurable_const).neg (C := ‖w‖ * η) fun t _ => by
      rw [abs_neg, abs_mul, abs_of_nonneg hη0]
      exact mul_le_mul_of_nonneg_right (hwn t) hη0
  have iz3 := h.integrableOn_disc_mu hβ hβb .s (c := fun t => -(w t * (lsa * β t)))
    (w.continuous.measurable.mul (measurable_const.mul hβ)).neg (C := ‖w‖ * lsa) fun t ht => by
      rw [abs_neg, abs_mul]
      refine mul_le_mul (hwn t) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_of_le_one_right hl0 (hβb t ht)
  have iz : IntegrableOn (fun t => Real.exp (-(γ * t)) * z t) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_disc_add (integrableOn_disc_add iz1 iz2) iz3)
      (fun t _ => by simp only [hz]; ring) measurableSet_Ioi
  have iy : IntegrableOn (fun t => Real.exp (-(γ * t)) * (w t * ρ t .s)) (Ioi 0) :=
    (h.integrableOn_disc_rho hβ hβb .s (c := fun t => w t) w.continuous.measurable (C := ‖w‖)
      fun t _ => hwn t)
  have hlim : Tendsto (fun t => Real.exp (-(γ * t)) * (w t * ρ t .s)) atTop (𝓝 0) :=
    tendsto_disc_zero hγ0 (C := ‖w‖ * ∑ y, ρ 0 y) fun t ht => by
      rw [abs_mul, abs_of_nonneg (h.nonneg ht .s)]
      exact mul_le_mul (hwn t) (h.le_sum hβ hβb ht .s) (h.nonneg ht .s) (norm_nonneg _)
  have hzi : ∀ t, 0 ≤ t → IntervalIntegrable z volume 0 t := by
    intro t ht
    refine ((hFi t).mul_continuousOn ((h.continuousOn .s).mono ?_)).add
      ((h.intervalIntegrable_flux hβ hβb ht).neg.continuousOn_mul (w.continuous.continuousOn))
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hdisc := disc_eq_of_integral (γ := γ) (C := w 0 * ρ 0 .s) (g := z)
    (h := fun t => w t * ρ t .s) hzi iz iy hy hlim
  -- assemble
  have hD : disc γ (fun t => (lsa * β t * (p - w t) - α) * μ t .s -
      min 0 (lsa * β t * (p - w t) - α) * ρ t .s) =
      disc γ (fun t => (lsa * p * β t - α) * μ t .s) + disc γ (fun t => η * p * ρ t .s) -
        disc γ (fun t => γ * (w t * ρ t .s)) + disc γ z := by
    rw [← disc_add i1 i2, ← disc_sub (integrableOn_disc_add i1 i2) i3,
      ← disc_add (integrableOn_disc_sub (integrableOn_disc_add i1 i2) i3) iz]
    refine disc_congr fun t _ => ?_
    simp only [hz, hg, hjbRhs, hbdef, hk]
    ring
  rw [hD, disc_const_mul, disc_const_mul, hdisc]
  ring

-- The integrand of the susceptible cost against an HJB solution is nonnegative for `0 ≤ a ≤ r`.
private theorem verification_integrand_nonneg {B a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    0 ≤ B * a - min 0 B * r := by
  rcases le_total 0 B with hB | hB
  · rw [min_eq_left hB]; simpa using mul_nonneg hB ha
  · rw [min_eq_right hB]; nlinarith

-- The activity of a susceptible agent that minimises the HJB equation: active exactly when
-- `λ^{SA} β t (φ̄(a) - w t) < α`.
private noncomputable def hjbActivity (m : AgentParams) (β : ℝ → ℝ) (α : ℝ) (w : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  if m.rateSA * β t * (phiBarA m - w t) - α < 0 then 1 else 0

private theorem measurable_hjbActivity {m : AgentParams} {β : ℝ → ℝ} {α : ℝ} {w : ℝ → ℝ}
    (hβ : Measurable β) (hw : Measurable w) : Measurable (hjbActivity m β α w) := by
  unfold hjbActivity
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
    measurable_const

-- Under a measurable `0 ≤ β ≤ 1`, a constant reward `α ≤ 1` and an HJB solution `w`, the HJB
-- activity is optimal from any nonnegative initial weights `p₀`, with value
-- `w 0 p₀(s) + φ̄(a) p₀(a) + φ̄(i) p₀(i) + φ(r) p₀(r) + φ(d) p₀(d)`.
private theorem isOptimalFrom_hjbActivity (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) {α : ℝ} (hα : α ≤ 1) {w : ℝ →ᵇ ℝ}
    (hw : IsHJBSolution m β α w) {p₀ : AgentState → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) :
    IsOptimalFrom m β (fun _ => α) (susceptibleFeedback (hjbActivity m β α w)) p₀
      (w 0 * p₀ .s + (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
        p₀ .d * m.terminalCost .d)) := by
  have hβb : ∀ t, 0 ≤ t → |β t| ≤ 1 := fun t _ => abs_le.2 ⟨by linarith [hβ0 t], hβ1 t⟩
  have hum := measurable_hjbActivity (m := m) (α := α) hβ w.continuous.measurable
  have hu0 : ∀ t, 0 ≤ hjbActivity m β α w t := fun t => by
    unfold hjbActivity; split_ifs <;> norm_num
  have hu1 : ∀ t, hjbActivity m β α w t ≤ 1 := fun t => by
    unfold hjbActivity; split_ifs <;> norm_num
  -- every law: `cost = w 0 ρ₀(s) + L[D] + (1 - α) L[μ(a) + μ(i)] + V`
  have key : ∀ ρ μ, IsStateActivityLaw m β ρ μ → ρ 0 = p₀ →
      cost m (fun _ => α) ρ μ = w 0 * p₀ .s + disc m.discount (fun t =>
          (m.rateSA * β t * (phiBarA m - w t) - α) * μ t .s -
            min 0 (m.rateSA * β t * (phiBarA m - w t) - α) * ρ t .s) +
        (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) +
        (phiBarA m * p₀ .a + phiBarI m * p₀ .i + p₀ .r * m.terminalCost .r +
          p₀ .d * m.terminalCost .d) := by
    intro ρ μ h h0
    have he := h.susceptible_eq hβ hβ0 hβ1 hw
    rw [h.cost_eq_constReward hβ hβb, h0] at *
    linarith
  refine isOptimalFrom_of (isFeedbackLaw_susceptibleFeedback hum hu0 hu1) ?_ ?_ ?_
  · obtain ⟨ρ, h, h0, -⟩ := exists_law_susceptibleFeedback m hβ hβ0 hβ1 hum hu0 hu1 hp₀
    exact ⟨ρ, h, h0⟩
  · intro ρ h h0
    rw [key ρ _ h h0, disc_eq_zero_of_ae (Eventually.of_forall fun t => ?_),
      disc_eq_zero_of_ae (Eventually.of_forall fun t => ?_)]
    · ring
    · simp [susceptibleFeedback]
    · simp only [susceptibleFeedback, ↓reduceIte, hjbActivity]
      split_ifs with hneg
      · rw [min_eq_right hneg.le]; ring
      · push Not at hneg; rw [min_eq_left hneg]; ring
  · intro ρ μ h h0
    rw [key ρ μ h h0]
    have hD : 0 ≤ disc m.discount (fun t =>
        (m.rateSA * β t * (phiBarA m - w t) - α) * μ t .s -
          min 0 (m.rateSA * β t * (phiBarA m - w t) - α) * ρ t .s) :=
      disc_nonneg fun t ht => verification_integrand_nonneg (h.activity_nonneg t ht .s)
        (h.activity_le t ht .s)
    have hY : 0 ≤ (1 - α) * disc m.discount (fun t => μ t .a + μ t .i) :=
      mul_nonneg (by linarith) (disc_nonneg fun t ht =>
        add_nonneg (h.activity_nonneg t ht _) (h.activity_nonneg t ht _))
    linarith

/-! ### The value function -/

-- An HJB solution exists for a measurable `0 ≤ β ≤ 1`: the fixed point of a contraction.
private theorem exists_isHJBSolution (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (α : ℝ) : ∃ w, IsHJBSolution m β α w := by
  have hb : Measurable fun r => m.rateSA * β r := measurable_const.mul hβ
  have hb0 : ∀ r, 0 ≤ m.rateSA * β r := fun r => mul_nonneg m.rateSA_nonneg (hβ0 r)
  have hbL : ∀ r, m.rateSA * β r ≤ m.rateSA := fun r =>
    mul_le_of_le_one_right m.rateSA_nonneg (hβ1 r)
  have hk : m.rateSA < m.discount + m.baselineRate + m.rateSA := by
    linarith [m.discount_pos, m.baselineRate_nonneg]
  have hc := contractingWith_hjbOpBCF (c := m.baselineRate * phiBarA m) (p := phiBarA m)
    (α := α) hb hb0 hbL hk
  exact ⟨ContractingWith.fixedPoint _ hc, fun t =>
    (congrArg (fun f : ℝ →ᵇ ℝ => f t) (ContractingWith.fixedPoint_isFixedPt hc)).symm⟩

-- The shift `r ↦ t + r`.
private def shiftMap (t : ℝ) : C(ℝ, ℝ) := ⟨fun r => t + r, by fun_prop⟩

-- If `w` solves the HJB equation of `β`, then `w (t + ·)` solves that of `β (t + ·)`.
private theorem IsHJBSolution.shift {m : AgentParams} {β : ℝ → ℝ} {α : ℝ} {w : ℝ →ᵇ ℝ}
    (hw : IsHJBSolution m β α w) (t : ℝ) :
    IsHJBSolution m (fun r => β (t + r)) α (w.compContinuous (shiftMap t)) := by
  intro r
  change w (t + r) = _
  rw [hw (t + r)]
  unfold hjbOp
  -- translate the ray `(t + r, ∞)` to `(r, ∞)`
  have htr := (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (measurableEmbedding_addLeft t) (fun q => Real.exp (-((m.discount + m.baselineRate +
      m.rateSA) * (q - (t + r)))) * hjbRhs (m.baselineRate * phiBarA m) (phiBarA m) α m.rateSA
        (fun r => m.rateSA * β r) q (w q)) (Ioi (t + r))
  rw [Set.preimage_const_add_Ioi, add_sub_cancel_left] at htr
  rw [← htr]
  refine setIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
  simp only [hjbRhs, BoundedContinuousFunction.compContinuous_apply, shiftMap,
    ContinuousMap.coe_mk]
  ring_nf

-- The costs from `p₀` depend on `β` only through its values on `[0, ∞)`.
private theorem costs_congr_beta {m : AgentParams} {β β' : ℝ → ℝ}
    (hββ' : ∀ t, 0 ≤ t → β t = β' t) (α : ℝ → ℝ) (p₀ : AgentState → ℝ) :
    costs m β α p₀ = costs m β' α p₀ := by
  ext J
  constructor
  · rintro ⟨ρ, μ, h, h0, rfl⟩
    exact ⟨ρ, μ, h.congr_beta fun t ht => by rw [hββ' t ht], h0, rfl⟩
  · rintro ⟨ρ, μ, h, h0, rfl⟩
    exact ⟨ρ, μ, h.congr_beta fun t ht => by rw [hββ' t ht], h0, rfl⟩

/-- **Value function of the presymptomatic-spread epidemic game.** For agent parameters `m`, an
infectious-activity process `β`, a constant activity reward `α`, a state `x` and a time `t`,
`valueFunction m β α x t` is the infimum of the costs (`cost`) of the state–activity laws from the
unit weight on `x` under the shifted process `r ↦ β (t + r)` and the reward `α`: both the running
cost and the terminal cost are discounted from time `t`. The infimum of a set of reals that is
empty or unbounded below is `0`.

Source: Olmez et al., arXiv:2206.02222v1, Section III.A, equation (2) (the value function
`v_t(x)`). The source's (2) minimises over its admissible controls, adapted to the state, with
the terminal term `e^{-γT} φ(X_T)`; here the infimum runs over all state–activity laws, and the
terminal cost is discounted from `t`, as the source's `v_t(r) = φ̄(r)`, `v_t(d) = φ̄(d)` and
Table I read. -/
noncomputable def valueFunction (m : AgentParams) (β : ℝ → ℝ) (α : ℝ) (x : AgentState)
    (t : ℝ) : ℝ :=
  sInf (costs m (fun r => β (t + r)) (fun _ => α) (Pi.single x 1))

-- The projection of `β` to `[0, 1]`.
private noncomputable def clampUnit (β : ℝ → ℝ) : ℝ → ℝ := fun t =>
  (Set.projIcc (0 : ℝ) 1 zero_le_one (β t) : ℝ)

private theorem measurable_clampUnit {β : ℝ → ℝ} (hβ : Measurable β) :
    Measurable (clampUnit β) :=
  (continuous_subtype_val.comp continuous_projIcc).measurable.comp hβ

private theorem clampUnit_nonneg (β : ℝ → ℝ) (t : ℝ) : 0 ≤ clampUnit β t :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (β t)).2.1

private theorem clampUnit_le_one (β : ℝ → ℝ) (t : ℝ) : clampUnit β t ≤ 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (β t)).2.2

private theorem clampUnit_eq {β : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ β t) (h1 : β t ≤ 1) :
    clampUnit β t = β t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩)

-- Optimality depends on `β` only through its values on `[0, ∞)`.
private theorem IsOptimalFrom.congr_beta {m : AgentParams} {β β' α : ℝ → ℝ}
    {u : ℝ → AgentState → ℝ} {p₀ : AgentState → ℝ} {v : ℝ}
    (hββ' : ∀ t, 0 ≤ t → β t = β' t) (h : IsOptimalFrom m β α u p₀ v) :
    IsOptimalFrom m β' α u p₀ v := by
  obtain ⟨hu, ⟨ρ, hρ, h0⟩, hall, hmin⟩ := h
  refine ⟨hu, ⟨ρ, hρ.congr_beta fun t ht => by rw [hββ' t ht], h0⟩,
    fun ρ hρ h0 => hall ρ (hρ.congr_beta fun t ht => by rw [hββ' t ht]) h0, ?_⟩
  rw [← costs_congr_beta hββ']
  exact hmin

-- Under a measurable `β ∈ [0, 1]` on `[0, ∞)` and `α ≤ 1`, a feedback law is optimal from `s` for
-- the problem started at `t ≥ 0`, with value the HJB solution of the clamped `β` at `t`.
private theorem isOptimalFrom_shift_s (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hβ1 : ∀ t, 0 ≤ t → β t ≤ 1) {α : ℝ} (hα : α ≤ 1)
    {w : ℝ →ᵇ ℝ} (hw : IsHJBSolution m (clampUnit β) α w) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u, IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) u (Pi.single .s 1) (w t) := by
  have hc := measurable_clampUnit hβ
  have hopt := isOptimalFrom_hjbActivity m (β := fun r => clampUnit β (t + r))
    (hc.comp (measurable_const_add t)) (fun r => clampUnit_nonneg _ _)
    (fun r => clampUnit_le_one _ _) hα (hw.shift t)
    (p₀ := Pi.single .s 1) (fun x => by by_cases hx : x = .s <;> simp [hx])
  have hopt' : IsOptimalFrom m (fun r => clampUnit β (t + r)) (fun _ => α)
      (susceptibleFeedback (hjbActivity m (fun r => clampUnit β (t + r)) α
        (w.compContinuous (shiftMap t)))) (Pi.single .s 1) (w t) := by
    convert hopt using 1
    simp [shiftMap]
  exact ⟨_, IsOptimalFrom.congr_beta (fun r hr =>
    clampUnit_eq (hβ0 _ (by linarith)) (hβ1 _ (by linarith))) hopt'⟩

-- Under a measurable `β ∈ [0, 1]` on `[0, ∞)` and `α ≤ 1`, the value function in `s` is the HJB
-- solution of the clamped `β` on `[0, ∞)`.
private theorem valueFunction_s_eq (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hβ1 : ∀ t, 0 ≤ t → β t ≤ 1) {α : ℝ} (hα : α ≤ 1)
    {w : ℝ →ᵇ ℝ} (hw : IsHJBSolution m (clampUnit β) α w) {t : ℝ} (ht : 0 ≤ t) :
    valueFunction m β α .s t = w t := by
  obtain ⟨u, hu⟩ := isOptimalFrom_shift_s m hβ hβ0 hβ1 hα hw ht
  exact hu.2.2.2.csInf_eq

-- Under a measurable `β ∈ [0, 1]` on `[0, ∞)` and `α ≤ 1`, a feedback law is optimal from `s` for
-- the problem started at `t ≥ 0`, with value `v_t(s)`.
private theorem exists_isOptimalFrom_valueFunction_s (m : AgentParams) {β : ℝ → ℝ}
    (hβ : Measurable β) (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hβ1 : ∀ t, 0 ≤ t → β t ≤ 1) {α : ℝ}
    (hα : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u, IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) u (Pi.single .s 1)
      (valueFunction m β α .s t) := by
  obtain ⟨w, hw⟩ := exists_isHJBSolution m (measurable_clampUnit hβ) (clampUnit_nonneg β)
    (clampUnit_le_one β) α
  rw [valueFunction_s_eq m hβ hβ0 hβ1 hα hw ht]
  exact isOptimalFrom_shift_s m hβ hβ0 hβ1 hα hw ht

-- The least value of `u ↦ B u` on `[0, 1]` is `min 0 B`.
private theorem isLeast_mul_Icc (B : ℝ) : IsLeast ((fun u => B * u) '' Icc 0 1) (min 0 B) := by
  refine ⟨?_, ?_⟩
  · rcases le_total 0 B with hB | hB
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [min_eq_left hB]⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [min_eq_right hB]⟩
  · rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    rcases le_total 0 B with hB | hB
    · rw [min_eq_left hB]; exact mul_nonneg hB hu0
    · rw [min_eq_right hB]; nlinarith

-- Under a measurable `β ∈ [0, 1]` on `[0, ∞)` and `α ≤ 1`, the value function in `s` is
-- continuous on `[0, ∞)` and solves the HJB equation in integral form and almost everywhere.
private theorem valueFunction_s_hjb (m : AgentParams) {β : ℝ → ℝ} (hβ : Measurable β)
    (hβ0 : ∀ t, 0 ≤ t → 0 ≤ β t) (hβ1 : ∀ t, 0 ≤ t → β t ≤ 1) {α : ℝ} (hα : α ≤ 1) :
    ContinuousOn (valueFunction m β α .s) (Ici 0) ∧
    (∀ T, 0 ≤ T → valueFunction m β α .s T = valueFunction m β α .s 0 +
      ∫ t in (0 : ℝ)..T, ((m.discount + m.baselineRate) * valueFunction m β α .s t -
        m.baselineRate * phiBarA m -
          min 0 (m.rateSA * β t * (phiBarA m - valueFunction m β α .s t) - α))) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ∃ d, HasDerivAt (valueFunction m β α .s) d t ∧
      IsLeast ((fun u => (m.rateSA * β t * (phiBarA m - valueFunction m β α .s t) - α) * u) ''
        Icc 0 1) (-d + (m.discount + m.baselineRate) * valueFunction m β α .s t -
          m.baselineRate * phiBarA m) := by
  have hcm := measurable_clampUnit hβ
  obtain ⟨w, hw⟩ := exists_isHJBSolution m hcm (clampUnit_nonneg β) (clampUnit_le_one β) α
  have hv : ∀ t, 0 ≤ t → valueFunction m β α .s t = w t := fun t ht =>
    valueFunction_s_eq m hβ hβ0 hβ1 hα hw ht
  have hcl : ∀ t, 0 ≤ t → clampUnit β t = β t := fun t ht => clampUnit_eq (hβ0 t ht) (hβ1 t ht)
  set b : ℝ → ℝ := fun r => m.rateSA * clampUnit β r with hbdef
  have hbm : Measurable b := measurable_const.mul hcm
  have hb0 : ∀ r, 0 ≤ b r := fun r => mul_nonneg m.rateSA_nonneg (clampUnit_nonneg β r)
  have hbL : ∀ r, b r ≤ m.rateSA := fun r =>
    mul_le_of_le_one_right m.rateSA_nonneg (clampUnit_le_one β r)
  have hk0 : 0 < m.discount + m.baselineRate + m.rateSA := by
    have := m.discount_pos; have := m.baselineRate_nonneg; have := m.rateSA_nonneg; positivity
  refine ⟨w.continuous.continuousOn.congr fun t ht => hv t ht, fun T hT => ?_, ?_⟩
  · rw [hv T hT, hv 0 le_rfl, integral_form_of_fixed hbm hb0 hbL hk0 w hw T]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hT] at hr
    simp only [hjbRhs, hbdef, hv r hr.1, hcl r hr.1]
    ring
  · filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_of_fixed hbm hb0 hbL hk0 w hw),
      ae_restrict_mem measurableSet_Ioi] with t hd ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds ht] with r hr using hv r (le_of_lt hr)
    · rw [hv t ht0]
      convert isLeast_mul_Icc (m.rateSA * β t * (phiBarA m - w t) - α) using 1
      simp only [hjbRhs, hbdef, hcl t ht0]
      ring

-- The critical level `β̄^crit = α / (λ^{SA} φ̄(a)) (1 + η / γ)` when `λ^{SA} φ̄(a) > 0`.
theorem lt_critBaseline_iff (m : AgentParams) {β α : ℝ} (h : 0 < m.rateSA * phiBarA m) :
    β < α / (m.rateSA * phiBarA m) * (1 + m.baselineRate / m.discount) ↔
      m.rateSA * β * phiBarA m * m.discount < α * (m.discount + m.baselineRate) := by
  have hγ := m.discount_pos
  have : α / (m.rateSA * phiBarA m) * (1 + m.baselineRate / m.discount) =
      α * (m.discount + m.baselineRate) / (m.rateSA * phiBarA m * m.discount) := by
    field_simp
  rw [this, lt_div_iff₀ (mul_pos h hγ)]
  constructor <;> intro hh <;> linarith [show β * (m.rateSA * phiBarA m * m.discount) =
    m.rateSA * β * phiBarA m * m.discount by ring]

-- The threshold `β^crit = α / (λ^{SA} φ̄(a))` when `λ^{SA} φ̄(a) > 0`.
theorem lt_crit_iff (m : AgentParams) {β α : ℝ} (h : 0 < m.rateSA * phiBarA m) :
    β < α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m < α := by
  rw [lt_div_iff₀ h]
  constructor <;> intro hh <;> linarith [show β * (m.rateSA * phiBarA m) =
    m.rateSA * β * phiBarA m by ring]

-- The three cases of the threshold `β^crit = α / (λ^{SA} φ̄(a))` when `λ^{SA} φ̄(a) > 0`.
private theorem crit_cases (m : AgentParams) {β α : ℝ} (h : 0 < m.rateSA * phiBarA m) :
    (β < α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m < α) ∧
    (β = α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m = α) ∧
    (α / (m.rateSA * phiBarA m) < β ↔ α < m.rateSA * β * phiBarA m) := by
  have e : m.rateSA * β * phiBarA m = β * (m.rateSA * phiBarA m) := by ring
  refine ⟨lt_crit_iff m h, ?_, ?_⟩
  · rw [eq_div_iff h.ne', e]
  · rw [div_lt_iff₀ h, e]

/-! ### Propositions 1 and 2 of the first source -/

/-- **The isolation threshold of the presymptomatic-spread mean-field game in the form `κ < α`.**
Let `m` be agent parameters (rates `λ^{SA}`, `λ^{AI}`, `λ^{AR}`, `λ^{IR}`, `λ^{ID} ≥ 0`, health
costs `c^h(a)`, `c^h(i)`, discount `γ > 0`, terminal cost `φ`) with no baseline infection,
`η = 0`; `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})` and
`φ̄(a) = (c^h(a) + λ^{AI} φ̄(i) + λ^{AR} φ(r)) / (γ + λ^{AI} + λ^{AR})`. Let the mean field be
constant: `β_t = β ≥ 0` and `α_t = α < 1`. Write `κ = λ^{SA} β φ̄(a)`, `δ_x` for the unit initial
weight on the state `x`, "`U ≡ c`" for the stationary feedback law with activity `c` in `s` and
`0` in every other state, "optimal with value `v`" for `IsOptimalFrom`, and "a.e." for almost
every `t > 0`.

1. Infected agents isolate: from `δ_a` and from `δ_i`, `U ≡ 0` is optimal with value `φ̄(a)`,
   resp. `φ̄(i)`, and every state–activity law from `δ_a`, resp. `δ_i`, with that cost has
   `μ_t(a) = μ_t(i) = 0` a.e.
2. If `κ < α`, then `U ≡ 1` is optimal from `δ_s` with value `(κ - α) / (λ^{SA} β + γ)`, and
   every state–activity law from `δ_s` with that cost has `μ_t(s) = ρ_t(s)` and
   `μ_t(a) = μ_t(i) = 0` a.e.
3. If `α ≤ κ`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity law
   from `δ_s` with cost `0` has `μ_t(a) = μ_t(i) = 0` a.e., and `μ_t(s) = 0` a.e. if `α < κ`.
4. If `λ^{SA} φ̄(a) > 0`, then, with `β^crit = α / (λ^{SA} φ̄(a))`: `β < β^crit` exactly when
   `κ < α`, `β = β^crit` exactly when `κ = α`, and `β > β^crit` exactly when `κ > α`.

Derived here, not the source's: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar,
M. West and P. G. Mehta, "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games",
arXiv:2111.10422v1, Section III.A, Proposition 1 and Remark 4, state the threshold as `β̄` against
`β^crit = ᾱ / (λ^{SA} φ̄(a))`, in their model (`λ^{AR} = 0`, `c^h(a) = 0`, `c^h(i) = 1`) and under
`λ^{SA}, λ^{AI} > 0` and `φ̄(i) > 0` (`isolation_threshold_and_equilibrium`). The comparison of
`κ` with `α` needs none of these, and item 4 relates it to `β^crit` in each case. -/
theorem isolation_threshold_kappa (m : AgentParams) (hη : m.baselineRate = 0)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : α < 1) :
    (IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .a 1) (phiBarA m) ∧
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .i 1) (phiBarI m) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .a 1 →
        cost m (fun _ => α) ρ μ = phiBarA m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .i 1 →
        cost m (fun _ => α) ρ μ = phiBarI m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0)) ∧
    (m.rateSA * β * phiBarA m < α →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
          ((m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount)) ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ =
            (m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0) ∧
    (α ≤ m.rateSA * β * phiBarA m →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1) 0 ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = 0 →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 ∧
            (α < m.rateSA * β * phiBarA m → μ t .s = 0)) ∧
    (0 < m.rateSA * phiBarA m →
      (β < α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m < α) ∧
      (β = α / (m.rateSA * phiBarA m) ↔ m.rateSA * β * phiBarA m = α) ∧
      (α / (m.rateSA * phiBarA m) < β ↔ α < m.rateSA * β * phiBarA m)) := by
  have hpos : ∀ y x : AgentState, 0 ≤ (Pi.single y (1 : ℝ) : AgentState → ℝ) x := fun y x => by
    by_cases hx : x = y
    · subst hx; simp
    · simp [hx]
  have hγ := m.discount_pos
  obtain ⟨hA, hAu⟩ := infected_isolate m measurable_const (B := |β|) (fun _ _ => hβ)
    (fun _ _ => le_rfl) hα.le (Pi.single .a 1) (hpos .a) (by simp)
  obtain ⟨hI, hIu⟩ := infected_isolate m measurable_const (B := |β|) (fun _ _ => hβ)
    (fun _ _ => le_rfl) hα.le (Pi.single .i 1) (hpos .i) (by simp)
  obtain ⟨h1, h2⟩ := susceptible_threshold m hβ hα.le
  have hthr : (m.rateSA * β * phiBarA m * m.discount < α * (m.discount + m.baselineRate) ↔
      m.rateSA * β * phiBarA m < α) := by
    rw [hη, add_zero]; exact mul_lt_mul_iff_left₀ hγ
  have hthr' : (α * (m.discount + m.baselineRate) ≤ m.rateSA * β * phiBarA m * m.discount ↔
      α ≤ m.rateSA * β * phiBarA m) := by
    rw [hη, add_zero]; exact mul_le_mul_iff_left₀ hγ
  have hthr'' : (α * (m.discount + m.baselineRate) < m.rateSA * β * phiBarA m * m.discount ↔
      α < m.rateSA * β * phiBarA m) := by
    rw [hη, add_zero]; exact mul_lt_mul_iff_left₀ hγ
  have hv1 : ((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
      (m.rateSA * β + m.discount + m.baselineRate) =
      (m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount) := by
    rw [hη]; ring_nf
  have hv0 : m.baselineRate * phiBarA m / (m.discount + m.baselineRate) = 0 := by
    rw [hη]; simp
  refine ⟨⟨by simpa using hA, by simpa using hI,
    fun ρ μ h h0 hc => hAu hα ρ μ h h0 (by simpa using hc),
    fun ρ μ h h0 hc => hIu hα ρ μ h h0 (by simpa using hc)⟩,
    fun hlt => ?_, fun hle => ?_, fun hp => crit_cases m hp⟩
  · obtain ⟨hopt, huniq⟩ := h1 (hthr.2 hlt)
    rw [hv1] at hopt huniq
    exact ⟨hopt, huniq hα⟩
  · obtain ⟨hopt, huniq, -⟩ := h2 (hthr'.2 hle)
    rw [hv0] at hopt huniq
    refine ⟨hopt, fun ρ μ h h0 hc => ?_⟩
    filter_upwards [huniq hα ρ μ h h0 hc] with t ht
    exact ⟨ht.1, ht.2.1, fun hlt => ht.2.2 (hthr''.2 hlt)⟩

/-- **Threshold activity and isolating equilibrium in the presymptomatic-spread mean-field game.**
Let `m` be agent parameters in the first source's model: no baseline infection, `η = 0`, no
transition `a → r`, `λ^{AR} = 0`, and no health cost in `a`, `c^h(a) = 0`; with rates
`λ^{SA} > 0`, `λ^{AI} > 0`, `λ^{IR}`, `λ^{ID} ≥ 0`, health cost `c^h(i)`, discount `γ > 0` and
terminal cost `φ`, such that `φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})`
is positive. Let the mean field be constant: `β_t = β̄ ≥ 0` and `α_t = ᾱ < 1`, and let
`β^crit = ᾱ / (λ^{SA} φ̄(a))`. Write `δ_x` for the unit initial weight on the state `x`,
"`U ≡ c`" for the stationary feedback law with activity `c` in `s` and `0` in every other state,
"optimal with value `v`" for `IsOptimalFrom`, and "a.e." for almost every `t > 0`.

1. `φ̄(a) = λ^{AI} φ̄(i) / (γ + λ^{AI})` (`phiBarA`).
2. Infected agents isolate: from `δ_a` and from `δ_i`, `U ≡ 0` is optimal with value `φ̄(a)`,
   resp. `φ̄(i)`, and every state–activity law from `δ_a`, resp. `δ_i`, with that cost has
   `μ_t(a) = μ_t(i) = 0` a.e.
3. If `β̄ < β^crit`, then `U ≡ 1` is optimal from `δ_s` with value
   `(λ^{SA} β̄ φ̄(a) - ᾱ) / (λ^{SA} β̄ + γ)`, and every state–activity law from `δ_s` with that
   cost has `μ_t(s) = ρ_t(s)` and `μ_t(a) = μ_t(i) = 0` a.e.
4. If `β̄ > β^crit`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity
   law from `δ_s` with cost `0` has `μ_t(s) = μ_t(a) = μ_t(i) = 0` a.e.
5. If `β̄ = β^crit`, then `U ≡ 0` is optimal from `δ_s` with value `0`, and every state–activity
   law from `δ_s` with cost `0` has `μ_t(a) = μ_t(i) = 0` a.e.
6. For a countable type `Θ` of attributes with a probability mass function `p` (weights
   `p(θ) ≥ 0` with sum `1`), agent parameters `m θ` with no baseline infection and initial
   weights `ρ₀(·; θ) ≥ 0` summing to `1`, there are state weights `ρ` with `ρ_0 = ρ₀` such that
   `U ≡ 1` for every attribute, with `β = 0` and `α_t = ∑_θ p(θ) (ρ₀(s; θ) + ρ_t(r; θ))`, is a
   mean-field equilibrium (`IsMeanFieldEquilibrium`: each attribute's law is optimal from its
   initial weights given `(β, α)`, and `β` and `α` are the `p`-weighted activities of the
   infectious agents and of the population, the recovered counted as active);
   `0 ≤ α_t ≤ 1` for all `t ≥ 0`; and `ρ_t(s; θ) = ρ₀(s; θ)` for all `t ≥ 0`.

Source: S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta,
"Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1:
Section II.A and Fig. 1 (the model, with `c^h(a) = 0` and `c^h(i) = 1`), Section III.A (items 1
and 2: `φ̄(a)`, and the optimal action `U^opt = 0` of an infected agent, with values `φ̄(i)` and
`φ̄(a)`), Proposition 1 (items 3–5, under `λ^{SA}, λ^{AI} > 0` and `φ̄(i) > 0`: the optimal
control of a susceptible agent is `U^opt = 1` if `β̄ < β^crit` and `U^opt = 0` if
`β̄ ≥ β^crit`, with its value; the source takes the optimal control to be unique, Section III.A
and Remark 2), Remark 4 (`β^crit`) and Proposition 2 in Section III.B (item 6). The source checks
only that these controls attain the values: its Appendix A treats `β̄ < β^crit` and
`β̄ > β^crit` by checking stationary solutions of the HJB equation. Not stated in the cited
source: the almost-everywhere form of the uniqueness and its proof, a general `c^h(i)`, the
statement without the source's `ᾱ > 0` and `β̄ < 1`, parameters per attribute and countably many
attributes in item 6, and the optimisation over all state–activity laws, which include those of
the source's controls adapted to `σ(X_t)`. Separate declarations: `isolation_threshold_kappa`,
the threshold for general parameters with `η = 0` as the comparison of `λ^{SA} β̄ φ̄(a)` with `ᾱ`
(derived here); `cost_eq_zero_at_threshold`, that at the threshold every law of a susceptible
agent whose infected states isolate is optimal (derived here); and `isOptimalFrom_noInfection`,
the optimality of the equilibrium's feedback law from every nonnegative initial law (after
Proposition 2(1)). -/
theorem isolation_threshold_and_equilibrium (m : AgentParams) (hη : m.baselineRate = 0)
    (hAR : m.rateAR = 0) (hca : m.healthCost .a = 0) (hSA : 0 < m.rateSA) (hAI : 0 < m.rateAI)
    (hφ : 0 < phiBarI m) {β α : ℝ} (hβ : 0 ≤ β) (hα : α < 1) :
    phiBarA m = m.rateAI * phiBarI m / (m.discount + m.rateAI) ∧
    (IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .a 1) (phiBarA m) ∧
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .i 1) (phiBarI m) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .a 1 →
        cost m (fun _ => α) ρ μ = phiBarA m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) ∧
      (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .i 1 →
        cost m (fun _ => α) ρ μ = phiBarI m →
        ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0)) ∧
    (β < α / (m.rateSA * phiBarA m) →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
          ((m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount)) ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ =
            (m.rateSA * β * phiBarA m - α) / (m.rateSA * β + m.discount) →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0) ∧
    (α / (m.rateSA * phiBarA m) < β →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1) 0 ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = 0 →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = 0 ∧ μ t .a = 0 ∧ μ t .i = 0) ∧
    (β = α / (m.rateSA * phiBarA m) →
      IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1) 0 ∧
        ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
          cost m (fun _ => α) ρ μ = 0 →
          ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) ∧
    (∀ (Θ : Type) [Countable Θ] (prob : Θ → ℝ), (∀ θ, 0 ≤ prob θ) → HasSum prob 1 →
      ∀ (ms : Θ → AgentParams), (∀ θ, (ms θ).baselineRate = 0) →
      ∀ (ρ₀ : Θ → AgentState → ℝ), (∀ θ x, 0 ≤ ρ₀ θ x) → (∀ θ, ∑ x, ρ₀ θ x = 1) →
        ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
          IsMeanFieldEquilibrium prob ms (fun _ => isolatingLaw 1) ρ (fun _ => 0)
            (fun t => ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r)) ∧
          (∀ t, 0 ≤ t → 0 ≤ ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ∧
            ∑' θ, prob θ * (ρ₀ θ .s + ρ θ t .r) ≤ 1) ∧
          ∀ θ t, 0 ≤ t → ρ θ t .s = ρ₀ θ .s) := by
  obtain ⟨hinf, h1, h2, h4⟩ := isolation_threshold_kappa m hη hβ hα
  have hγ := m.discount_pos
  have hφa : phiBarA m = m.rateAI * phiBarI m / (m.discount + m.rateAI) := by
    simp only [phiBarA, hca, hAR, zero_mul, add_zero, zero_add]
  have hpa : 0 < phiBarA m := by
    rw [hφa]
    exact div_pos (mul_pos hAI hφ) (by linarith)
  obtain ⟨hlt, heq, hgt⟩ := h4 (mul_pos hSA hpa)
  refine ⟨hφa, hinf, fun h => h1 (hlt.1 h), fun h => ?_, fun h => ?_,
    fun Θ _ prob hprob hsum ms hηs ρ₀ hρ₀ hρ₀1 =>
      fully_observed_equilibrium prob hprob hsum ms hηs ρ₀ hρ₀ hρ₀1⟩
  · obtain ⟨hopt, hu⟩ := h2 (hgt.1 h).le
    refine ⟨hopt, fun ρ μ hl h0 hc => ?_⟩
    filter_upwards [hu ρ μ hl h0 hc] with t ht
    exact ⟨ht.2.2 (hgt.1 h), ht.1, ht.2.1⟩
  · obtain ⟨hopt, hu⟩ := h2 (heq.1 h).ge
    refine ⟨hopt, fun ρ μ hl h0 hc => ?_⟩
    filter_upwards [hu ρ μ hl h0 hc] with t ht
    exact ⟨ht.1, ht.2.1⟩

/-- **At the isolation threshold of the presymptomatic-spread mean-field game, every law of a
susceptible agent that isolates its infected states has cost `0`.** Let `m` be agent parameters
(rates `λ^{SA}`, `λ^{AI}`, `λ^{AR}`, `λ^{IR}`, `λ^{ID} ≥ 0`, health costs `c^h(a)`, `c^h(i)`,
discount `γ > 0`, terminal cost `φ`) with no baseline infection, `η = 0`, let the mean field be
constant, `β_t = β ≥ 0` and `α_t = α < 1`, and let `α = κ = λ^{SA} β φ̄(a)`, with `φ̄(a)` as in
`isolation_threshold_kappa`; this is `β = β^crit` when `λ^{SA} φ̄(a) > 0`. Every state–activity
law `(ρ, μ)` under `β` from the unit weight on `s` with `μ_t(a) = μ_t(i) = 0` for almost every
`t > 0` has cost `0`, the optimal value there, whatever its activity in `s`: at the threshold,
every activity of a susceptible agent whose infected states isolate is optimal, stationary or
not.

Derived here, not stated in the source: for `β̄ ≥ β^crit`, Proposition 1 of S. Y. Olmez,
S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta, "Modeling Presymptomatic
Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1, states only that `U ≡ 0` is
optimal with value `0`; the source assumes the optimal control unique (Section III.A,
Remark 2), and its Appendix A treats `β̄ > β^crit` only. -/
theorem cost_eq_zero_at_threshold (m : AgentParams) (hη : m.baselineRate = 0) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : α < 1) (heq : α = m.rateSA * β * phiBarA m) (ρ μ : ℝ → AgentState → ℝ)
    (h : IsStateActivityLaw m (fun _ => β) ρ μ) (h0 : ρ 0 = Pi.single .s 1)
    (hiso : ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) :
    cost m (fun _ => α) ρ μ = 0 := by
  have he : α * (m.discount + m.baselineRate) = m.rateSA * β * phiBarA m * m.discount := by
    rw [hη, add_zero, heq]
  have hle : α * (m.discount + m.baselineRate) ≤ m.rateSA * β * phiBarA m * m.discount := he.le
  rw [((susceptible_threshold m hβ hα.le).2 hle).2.2 he ρ μ h h0 hiso, hη]
  simp

/-! ### Propositions 1, 3 and 6 of the second source -/

/-- **Value functions, critical activity and equilibrium of a fully observed rational agent.**
Let `m` be agent parameters (baseline infection rate `η ≥ 0`; rates `λ^{SA}`, `λ^{AI}`, `λ^{AR}`,
`λ^{IR}`, `λ^{ID} ≥ 0`; health costs `c^h(a)`, `c^h(i)`; discount `γ > 0`; terminal cost `φ`), with
`φ̄(i) = (c^h(i) + λ^{IR} φ(r) + λ^{ID} φ(d)) / (γ + λ^{IR} + λ^{ID})` and
`φ̄(a) = (c^h(a) + λ^{AI} φ̄(i) + λ^{AR} φ(r)) / (γ + λ^{AI} + λ^{AR})`, and let the activity
reward be a constant `α < 1`. Write `v_t(x)` for `valueFunction m β α x t`, `δ_x` for the unit
initial weight on the state `x`, "`U ≡ c`" for the stationary feedback law with activity `c` in
`s` and `0` in every other state, "optimal with value `v`" for `IsOptimalFrom`, and "a.e." for
almost every time `> 0`.

1. Let `β` be measurable with `0 ≤ β_t ≤ 1` for `t ≥ 0`. For `t ≥ 0`, under the shifted process
   `r ↦ β_{t+r}`, `U ≡ 0` is optimal from `δ_a` with value `φ̄(a)` and from `δ_i` with value
   `φ̄(i)`, so `v_t(a) = φ̄(a)` and `v_t(i) = φ̄(i)`, and every state–activity law from `δ_a`,
   resp. `δ_i`, with that cost has `μ_r(a) = μ_r(i) = 0` a.e.; and some feedback law is optimal
   from `δ_s` with value `v_t(s)`, so the least cost is attained by a feedback law, one of the
   source's admissible controls. The function `t ↦ v_t(s)` is continuous on `[0, ∞)` and solves
   the HJB equation
   `-v'_t(s) + (γ + η) v_t(s) = η φ̄(a) + min_{u ∈ [0, 1]} (λ^{SA} β_t (φ̄(a) - v_t(s)) - α) u`,
   in integral form on `[0, T]` for every `T ≥ 0` (`min_{u ∈ [0, 1]} B u = min 0 B`), and with a
   derivative at a.e. `t`.
2. Let `β_t = β̄ ≥ 0` be constant, and write `κ = λ^{SA} β̄ φ̄(a) γ`. If `κ < α (γ + η)`, then
   `U ≡ 1` is optimal from `δ_s` with value `((λ^{SA} β̄ + η) φ̄(a) - α) / (λ^{SA} β̄ + γ + η)`,
   which is `v_t(s)` for every `t`, and every state–activity law from `δ_s` with that cost has
   `μ_t(s) = ρ_t(s)` and `μ_t(a) = μ_t(i) = 0` a.e. If `α (γ + η) ≤ κ`, then `U ≡ 0` is optimal
   from `δ_s` with value `η φ̄(a) / (γ + η)`, which is `v_t(s)` for every `t`; every
   state–activity law from `δ_s` with that cost has `μ_t(a) = μ_t(i) = 0` a.e., and `μ_t(s) = 0`
   a.e. if `α (γ + η) < κ`; and if `α (γ + η) = κ`, every state–activity law from `δ_s` with
   `μ_t(a) = μ_t(i) = 0` a.e. has that cost. If `λ^{SA} φ̄(a) > 0`, then `κ < α (γ + η)` exactly
   when `β̄ < β̄^crit = α / (λ^{SA} φ̄(a)) (1 + η / γ)`.
3. For a finite type `Θ` of attributes with weights `p(θ)` and agent parameters `m θ`, every
   equilibrium of the infectious activity for the reward `α` (`IsEquilibriumForReward`) has
   `β_t = 0` a.e.; and for all initial weights `ρ₀(·; θ) ≥ 0` there are state weights `ρ` with
   `ρ_0 = ρ₀` such that `U ≡ 1` if `α ≥ 0`, and `U ≡ 0` if `α < 0`, for every attribute, with
   `β = 0`, is such an equilibrium, in which that law is optimal from every nonnegative initial
   law.

Source: Olmez et al., arXiv:2206.02222v1: Proposition 1 with Table I in Section III.A (item 1;
the source omits its proof), Proposition 3 in Section IV.A with its proof in Appendix A (item 2,
under `φ̄(i) > 0`: the optimal control `U^opt = 1`, resp. `0`, and its value; the appendix
checks stationary solutions of the HJB equation for `β̄ < β̄^crit` and `β̄ > β̄^crit`, through
the comparison of `λ^{SA} β̄ γ φ̄(a)` with `α (γ + η)`), and Proposition 6 in Section V.A
(item 3, the equilibrium `β_t = 0` for all `t ≥ 0`, as unique; the source omits its proof). Not
stated in the cited source: the precise sense of the HJB equation (integral form and an
almost-everywhere derivative, for measurable `β`) and its proof, by a contraction fixed point
and a verification argument; the almost-everywhere uniqueness of the optimal activity, and its
failure at `κ = α (γ + η)`; the threshold `κ < α (γ + η)` without `λ^{SA} φ̄(a) > 0`; the
uniqueness of the equilibrium almost everywhere, not for all `t`; and the statement with
`η ≥ 0`, a general `c^h`, and without the source's `φ̄(i) > 0` and `β̄ ≤ 1`. -/
theorem critical_transmission_level (m : AgentParams) {α : ℝ} (hα : α < 1) :
    (∀ β : ℝ → ℝ, Measurable β → (∀ t, 0 ≤ t → 0 ≤ β t ∧ β t ≤ 1) →
      (∀ t, 0 ≤ t →
        IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) (isolatingLaw 0) (Pi.single .a 1)
          (phiBarA m) ∧
        IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) (isolatingLaw 0) (Pi.single .i 1)
          (phiBarI m) ∧
        valueFunction m β α .a t = phiBarA m ∧ valueFunction m β α .i t = phiBarI m ∧
        (∀ ρ μ, IsStateActivityLaw m (fun r => β (t + r)) ρ μ → ρ 0 = Pi.single .a 1 →
          cost m (fun _ => α) ρ μ = phiBarA m →
          ∀ᵐ r ∂volume.restrict (Ioi 0), μ r .a = 0 ∧ μ r .i = 0) ∧
        (∀ ρ μ, IsStateActivityLaw m (fun r => β (t + r)) ρ μ → ρ 0 = Pi.single .i 1 →
          cost m (fun _ => α) ρ μ = phiBarI m →
          ∀ᵐ r ∂volume.restrict (Ioi 0), μ r .a = 0 ∧ μ r .i = 0) ∧
        ∃ u, IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) u (Pi.single .s 1)
          (valueFunction m β α .s t)) ∧
      ContinuousOn (valueFunction m β α .s) (Ici 0) ∧
      (∀ T, 0 ≤ T → valueFunction m β α .s T = valueFunction m β α .s 0 +
        ∫ t in (0 : ℝ)..T, ((m.discount + m.baselineRate) * valueFunction m β α .s t -
          m.baselineRate * phiBarA m -
            min 0 (m.rateSA * β t * (phiBarA m - valueFunction m β α .s t) - α))) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∃ d, HasDerivAt (valueFunction m β α .s) d t ∧
        IsLeast ((fun u => (m.rateSA * β t * (phiBarA m - valueFunction m β α .s t) - α) * u) ''
          Icc 0 1) (-d + (m.discount + m.baselineRate) * valueFunction m β α .s t -
            m.baselineRate * phiBarA m)) ∧
    (∀ β : ℝ, 0 ≤ β →
      (m.rateSA * β * phiBarA m * m.discount < α * (m.discount + m.baselineRate) →
        IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 1) (Pi.single .s 1)
            (((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
              (m.rateSA * β + m.discount + m.baselineRate)) ∧
          (∀ t, valueFunction m (fun _ => β) α .s t =
            ((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
              (m.rateSA * β + m.discount + m.baselineRate)) ∧
          ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
            cost m (fun _ => α) ρ μ = ((m.rateSA * β + m.baselineRate) * phiBarA m - α) /
              (m.rateSA * β + m.discount + m.baselineRate) →
            ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .s = ρ t .s ∧ μ t .a = 0 ∧ μ t .i = 0) ∧
      (α * (m.discount + m.baselineRate) ≤ m.rateSA * β * phiBarA m * m.discount →
        IsOptimalFrom m (fun _ => β) (fun _ => α) (isolatingLaw 0) (Pi.single .s 1)
            (m.baselineRate * phiBarA m / (m.discount + m.baselineRate)) ∧
          (∀ t, valueFunction m (fun _ => β) α .s t =
            m.baselineRate * phiBarA m / (m.discount + m.baselineRate)) ∧
          (∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
            cost m (fun _ => α) ρ μ = m.baselineRate * phiBarA m / (m.discount + m.baselineRate) →
            ∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0 ∧
              (α * (m.discount + m.baselineRate) < m.rateSA * β * phiBarA m * m.discount →
                μ t .s = 0)) ∧
          (α * (m.discount + m.baselineRate) = m.rateSA * β * phiBarA m * m.discount →
            ∀ ρ μ, IsStateActivityLaw m (fun _ => β) ρ μ → ρ 0 = Pi.single .s 1 →
            (∀ᵐ t ∂volume.restrict (Ioi 0), μ t .a = 0 ∧ μ t .i = 0) →
            cost m (fun _ => α) ρ μ =
              m.baselineRate * phiBarA m / (m.discount + m.baselineRate))) ∧
      (0 < m.rateSA * phiBarA m →
        (β < α / (m.rateSA * phiBarA m) * (1 + m.baselineRate / m.discount) ↔
          m.rateSA * β * phiBarA m * m.discount < α * (m.discount + m.baselineRate)))) ∧
    (∀ (Θ : Type) [Fintype Θ] (prob : Θ → ℝ) (ms : Θ → AgentParams),
      (∀ (ψ ρ : Θ → ℝ → AgentState → ℝ) (β : ℝ → ℝ),
        IsEquilibriumForReward prob ms ψ ρ β (fun _ => α) →
        ∀ᵐ t ∂volume.restrict (Ioi 0), β t = 0) ∧
      ∀ ρ₀ : Θ → AgentState → ℝ, (∀ θ x, 0 ≤ ρ₀ θ x) →
        ∃ ρ : Θ → ℝ → AgentState → ℝ, (∀ θ, ρ θ 0 = ρ₀ θ) ∧
          IsEquilibriumForReward prob ms (fun _ => isolatingLaw (if 0 ≤ α then 1 else 0)) ρ
            (fun _ => 0) (fun _ => α) ∧
          ∀ θ (p₀ : AgentState → ℝ), (∀ x, 0 ≤ p₀ x) → ∃ v, IsOptimalFrom (ms θ) (fun _ => 0)
            (fun _ => α) (isolatingLaw (if 0 ≤ α then 1 else 0)) p₀ v) := by
  have hpos : ∀ y x : AgentState, 0 ≤ (Pi.single y (1 : ℝ) : AgentState → ℝ) x := fun y x => by
    by_cases hx : x = y
    · subst hx; simp
    · simp [hx]
  refine ⟨fun β hβ hβm => ?_, fun β hβ => ?_, fun Θ _ prob ms =>
    ⟨fun ψ ρ β h => h.ae_beta_eq_zero hα, fun ρ₀ hρ₀ =>
      exists_isEquilibriumForReward_zero prob ms hα.le ρ₀ hρ₀⟩⟩
  · obtain ⟨hc, hint, hae⟩ := valueFunction_s_hjb m hβ (fun t ht => (hβm t ht).1)
      (fun t ht => (hβm t ht).2) hα.le
    refine ⟨fun t ht => ?_, hc, hint, hae⟩
    have hβt : Measurable fun r => β (t + r) := hβ.comp (measurable_const_add t)
    have h0 : ∀ r, 0 ≤ r → 0 ≤ β (t + r) := fun r hr => (hβm _ (by linarith)).1
    have hb : ∀ r, 0 ≤ r → |β (t + r)| ≤ 1 := fun r hr =>
      abs_le.2 ⟨by linarith [(hβm (t + r) (by linarith)).1], (hβm _ (by linarith)).2⟩
    obtain ⟨hA, hAu⟩ := infected_isolate m hβt h0 hb hα.le (Pi.single .a 1) (hpos .a) (by simp)
    obtain ⟨hI, hIu⟩ := infected_isolate m hβt h0 hb hα.le (Pi.single .i 1) (hpos .i) (by simp)
    have hA' : IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) (isolatingLaw 0)
        (Pi.single .a 1) (phiBarA m) := by simpa using hA
    have hI' : IsOptimalFrom m (fun r => β (t + r)) (fun _ => α) (isolatingLaw 0)
        (Pi.single .i 1) (phiBarI m) := by simpa using hI
    exact ⟨hA', hI', hA'.2.2.2.csInf_eq, hI'.2.2.2.csInf_eq,
      fun ρ μ h h0 hcost => hAu hα ρ μ h h0 (by simpa using hcost),
      fun ρ μ h h0 hcost => hIu hα ρ μ h h0 (by simpa using hcost),
      exists_isOptimalFrom_valueFunction_s m hβ (fun t ht => (hβm t ht).1)
        (fun t ht => (hβm t ht).2) hα.le ht⟩
  · obtain ⟨h1, h2⟩ := susceptible_threshold m hβ hα.le
    refine ⟨fun hlt => ?_, fun hle => ?_, fun hp => lt_critBaseline_iff m hp⟩
    · obtain ⟨hopt, hu⟩ := h1 hlt
      exact ⟨hopt, fun t => hopt.2.2.2.csInf_eq, hu hα⟩
    · obtain ⟨hopt, hu, he⟩ := h2 hle
      exact ⟨hopt, fun t => hopt.2.2.2.csInf_eq, hu hα, he⟩

end Domains.Biology.Epidemiology.PresymptomaticMeanFieldGame
