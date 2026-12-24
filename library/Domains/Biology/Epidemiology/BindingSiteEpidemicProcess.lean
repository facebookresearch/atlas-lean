/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.BindingSiteBranchingProcess
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-!
# The finite-population SI epidemic on a monogamous partnership network

The stochastic model of Lashari and Trapman with `n = 1` binding site per individual. Individuals
enter the sexually active population at rate `μ N` and each leaves at rate `μ`. An entrant has a
partner with probability `p_in = 1 - F`, where `F = freeSiteFractionRoot ρ σ`, and then pairs with
a uniformly chosen individual that has no partner; otherwise it enters without a partner. Two
individuals without a partner form a partnership at rate `ρ / N`, a partnership separates at rate
`σ`, and when an individual leaves its partnership ends. An infected individual infects its
susceptible partner at rate `β`; infection is permanent until the carrier leaves.

Because individuals are exchangeable, the epidemic is a continuous-time Markov chain on the
counts of a `State`: individuals without a partner, susceptible or infected; partnerships of two
susceptibles, of a susceptible and an infected, and of two infected; and the number of free
binding sites of infected individuals created so far (`State.created`), which counts the
individuals of the free-binding-site branching process that the source follows.

## Main definitions

* `Parameters`: the positive rates `ρ`, `σ`, `μ`, `β`, with `Parameters.pIn`.
* `State`, `Event`, `Parameters.eventRate`, `eventSucc`: the counts, the sixteen kinds of event
  of the chain, their rates for an expected population size `N` and the state after each.
* `Parameters.inputMeasure`: the law of the steps that drive the chain by the jump-chain and
  holding-time construction of `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold`
  (`EventJumpHold`); `Parameters.stateAt` is the path and `ProbabilityTheory.ctmcJumpChain` the
  chain of states visited.
* `State.freeSiteFraction`: the fraction of binding sites that are free.
* `Parameters.IsNetworkStationary`: a probability distribution of partnership configurations
  without infection that satisfies the global balance equations of the chain.
* `seedInfection` and `Parameters.probFewerThanFreeSites`: the probability, from a stationary
  partnership configuration in which one individual without a partner is infected, that fewer
  than `K` free binding sites of infected individuals are ever created, the first one included.

## References

* A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic partnership
  network*, Journal of Mathematical Biology 76(1) (2018) 265–294,
  <https://doi.org/10.1007/s00285-017-1147-0>: Section 2 (the model with `n` binding sites) and
  Section 3.
* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.6 (construction of the
  chain).
-/

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

namespace Domains.Biology.Epidemiology.BindingSiteEpidemicProcess

open Domains.Biology.Epidemiology.BindingSiteBranchingProcess

/-- **Rates of the monogamous partnership epidemic.** The pairing rate `ρ`, the separation rate
`σ`, the per-capita leaving rate `μ` and the transmission rate `β` of an infected–susceptible
partnership, all positive.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Table 1 (with `n = 1`). -/
structure Parameters where
  /-- The rate `ρ` at which individuals without a partner pair (per `N`, see `eventRate`). -/
  ρ : ℝ
  /-- The separation rate `σ` per partnership. -/
  σ : ℝ
  /-- The leaving rate `μ` per individual; entrants arrive at rate `μ N`. -/
  μ : ℝ
  /-- The transmission rate `β` per infected–susceptible partnership. -/
  β : ℝ
  ρ_pos : 0 < ρ
  σ_pos : 0 < σ
  μ_pos : 0 < μ
  β_pos : 0 < β

/-- **Counts describing the epidemic.** `s` and `i` are the numbers of susceptible and infected
individuals without a partner; `ss`, `si` and `ii` the numbers of partnerships of two
susceptibles, of a susceptible and an infected, and of two infected; `created` the number of
free binding sites of infected individuals created so far, the seeded one included (an infected
individual that regains a free binding site, by the end of a partnership with a susceptible or by
the end of a partnership of two infected individuals, creates one for each infected member that
survives it).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (the state of the Markov
chain, lumped by the exchangeability of individuals). -/
structure State where
  /-- Susceptible individuals without a partner. -/
  s : ℕ
  /-- Infected individuals without a partner. -/
  i : ℕ
  /-- Partnerships of two susceptible individuals. -/
  ss : ℕ
  /-- Partnerships of a susceptible and an infected individual. -/
  si : ℕ
  /-- Partnerships of two infected individuals. -/
  ii : ℕ
  /-- Number of free binding sites of infected individuals created so far. -/
  created : ℕ
  deriving DecidableEq

/-- The counts as a tuple. -/
def State.toProd (x : State) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.s, x.i, x.ss, x.si, x.ii, x.created)

theorem State.toProd_injective : Function.Injective State.toProd := by
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  simp only [State.toProd, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

instance : Countable State := State.toProd_injective.countable

/-- The discrete σ-algebra on the countable set of states. -/
instance : MeasurableSpace State := ⊤

instance : MeasurableSingletonClass State := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- **Events of the epidemic chain.** An entrant arrives without a partner, or pairs with an
uninfected or an infected individual without a partner; an individual leaves (a susceptible or an
infected one without a partner, a member of a partnership of two susceptibles, the susceptible or
the infected member of a mixed partnership, a member of a partnership of two infected); a
partnership separates (of each of the three kinds); two individuals without a partner pair (of
each of the three kinds); an infected individual infects its susceptible partner.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2. -/
inductive Event where
  | entrantAlone
  | entrantPairsSusceptible
  | entrantPairsInfected
  | leaveSusceptibleAlone
  | leaveInfectedAlone
  | leaveFromSusceptiblePair
  | leaveSusceptibleOfMixedPair
  | leaveInfectedOfMixedPair
  | leaveFromInfectedPair
  | separateSusceptiblePair
  | separateMixedPair
  | separateInfectedPair
  | pairSusceptibles
  | pairSusceptibleInfected
  | pairInfecteds
  | transmit
  deriving DecidableEq

-- `deriving Fintype` fails on this inductive type (the generated instance has metavariables),
-- so the list of its sixteen constructors is given by hand.
instance : Fintype Event :=
  ⟨{.entrantAlone, .entrantPairsSusceptible, .entrantPairsInfected, .leaveSusceptibleAlone,
    .leaveInfectedAlone, .leaveFromSusceptiblePair, .leaveSusceptibleOfMixedPair,
    .leaveInfectedOfMixedPair, .leaveFromInfectedPair, .separateSusceptiblePair,
    .separateMixedPair, .separateInfectedPair, .pairSusceptibles, .pairSusceptibleInfected,
    .pairInfecteds, .transmit}, fun e => by cases e <;> decide⟩

/-- **State after an event.** The counts after each kind of event at `x`; counts that an event
would take below `0` stay at `0` (truncated subtraction), which only happens for events whose rate
at `x` is `0`. The count `created` of free binding sites of infected individuals grows by `1` when
a partnership of an infected and a susceptible individual ends by separation or by the death of the
susceptible one, and when a partnership of two infected individuals ends by the death of one of
them (the survivor regains a free site); by `2` when it ends by separation. It does not change at
any other event.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2. -/
def eventSucc : Event → State → State
  | .entrantAlone, x => { x with s := x.s + 1 }
  | .entrantPairsSusceptible, x => { x with s := x.s - 1, ss := x.ss + 1 }
  | .entrantPairsInfected, x => { x with i := x.i - 1, si := x.si + 1 }
  | .leaveSusceptibleAlone, x => { x with s := x.s - 1 }
  | .leaveInfectedAlone, x => { x with i := x.i - 1 }
  | .leaveFromSusceptiblePair, x => { x with ss := x.ss - 1, s := x.s + 1 }
  | .leaveSusceptibleOfMixedPair, x =>
      { x with si := x.si - 1, i := x.i + 1, created := x.created + 1 }
  | .leaveInfectedOfMixedPair, x => { x with si := x.si - 1, s := x.s + 1 }
  | .leaveFromInfectedPair, x => { x with ii := x.ii - 1, i := x.i + 1, created := x.created + 1 }
  | .separateSusceptiblePair, x => { x with ss := x.ss - 1, s := x.s + 2 }
  | .separateMixedPair, x =>
      { x with si := x.si - 1, s := x.s + 1, i := x.i + 1, created := x.created + 1 }
  | .separateInfectedPair, x => { x with ii := x.ii - 1, i := x.i + 2, created := x.created + 2 }
  | .pairSusceptibles, x => { x with s := x.s - 2, ss := x.ss + 1 }
  | .pairSusceptibleInfected, x => { x with s := x.s - 1, i := x.i - 1, si := x.si + 1 }
  | .pairInfecteds, x => { x with i := x.i - 2, ii := x.ii + 1 }
  | .transmit, x => { x with si := x.si - 1, ii := x.ii + 1 }

namespace Parameters

variable (p : Parameters)

/-- **The probability `p_in` that an entrant has a partner.** `1 - F` with
`F = freeSiteFractionRoot ρ σ`, the choice that makes the number of partners of an individual
stationary.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2, Eqs. (1) and (2). -/
noncomputable def pIn : ℝ := 1 - freeSiteFractionRoot p.ρ p.σ

theorem freeSiteFractionRoot_pos : 0 < freeSiteFractionRoot p.ρ p.σ := by
  have hρ := p.ρ_pos
  have hσ := p.σ_pos
  unfold freeSiteFractionRoot
  refine div_pos ?_ (by positivity)
  have : p.σ < √(p.σ ^ 2 + 4 * p.ρ * p.σ) := by
    rw [Real.lt_sqrt hσ.le]
    nlinarith [mul_pos hρ hσ]
  linarith

theorem freeSiteFractionRoot_lt_one : freeSiteFractionRoot p.ρ p.σ < 1 := by
  have hρ := p.ρ_pos
  have hσ := p.σ_pos
  unfold freeSiteFractionRoot
  rw [div_lt_one (by positivity)]
  have : √(p.σ ^ 2 + 4 * p.ρ * p.σ) < p.σ + 2 * p.ρ := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [mul_pos hρ hρ]
  linarith

theorem pIn_nonneg : 0 ≤ p.pIn := by
  unfold pIn
  linarith [p.freeSiteFractionRoot_lt_one]

theorem pIn_le_one : p.pIn ≤ 1 := by
  unfold pIn
  linarith [p.freeSiteFractionRoot_pos]

/-- **Event rates for the expected population size `N`.** At the state `x`, with
one binding site per individual (`n = 1`), `pIn` the probability `p_in` and
`f = x.s + x.i` individuals without a partner:

* an entrant arrives alone at rate `μ N (1 - p_in)`, and also at rate `μ N p_in` when `f = 0`
  (no one to pair with); it pairs with a susceptible at rate `μ N p_in x.s / f` and with an
  infected at rate `μ N p_in x.i / f`;
* each individual leaves at rate `μ`: `μ x.s`, `μ x.i`, `2 μ x.ss`, `μ x.si` (the susceptible
  one), `μ x.si` (the infected one) and `2 μ x.ii`;
* each partnership separates at rate `σ`: `σ x.ss`, `σ x.si`, `σ x.ii`;
* two individuals without a partner pair at rate `ρ / N` per pair: `ρ/N · x.s (x.s - 1)/2`,
  `ρ/N · x.s x.i`, `ρ/N · x.i (x.i - 1)/2`;
* transmission at rate `β x.si`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (entrants at rate `μ N`,
leaving at rate `μ`, pairing at rate `ρ / (n N)` per pair of free binding sites with `n = 1`,
separation at rate `σ`, transmission at rate `β`, entrants partnered with probability `p_in`
and paired with a uniformly chosen free binding site). The convention that an entrant stays
alone when no individual is without a partner is not in the source. -/
noncomputable def eventRate (N : ℕ) : Event → State → ℝ
  | .entrantAlone, x =>
      p.μ * N * (1 - p.pIn) + (if x.s + x.i = 0 then p.μ * N * p.pIn else 0)
  | .entrantPairsSusceptible, x => p.μ * N * p.pIn * ((x.s : ℝ) / ((x.s : ℝ) + x.i))
  | .entrantPairsInfected, x => p.μ * N * p.pIn * ((x.i : ℝ) / ((x.s : ℝ) + x.i))
  | .leaveSusceptibleAlone, x => p.μ * x.s
  | .leaveInfectedAlone, x => p.μ * x.i
  | .leaveFromSusceptiblePair, x => 2 * p.μ * x.ss
  | .leaveSusceptibleOfMixedPair, x => p.μ * x.si
  | .leaveInfectedOfMixedPair, x => p.μ * x.si
  | .leaveFromInfectedPair, x => 2 * p.μ * x.ii
  | .separateSusceptiblePair, x => p.σ * x.ss
  | .separateMixedPair, x => p.σ * x.si
  | .separateInfectedPair, x => p.σ * x.ii
  | .pairSusceptibles, x => p.ρ / N * ((x.s : ℝ) * ((x.s : ℝ) - 1) / 2)
  | .pairSusceptibleInfected, x => p.ρ / N * ((x.s : ℝ) * x.i)
  | .pairInfecteds, x => p.ρ / N * ((x.i : ℝ) * ((x.i : ℝ) - 1) / 2)
  | .transmit, x => p.β * x.si

/-- **Event rates are nonnegative.** -/
theorem eventRate_nonneg (N : ℕ) (e : Event) (x : State) : 0 ≤ p.eventRate N e x := by
  have hρ := p.ρ_pos
  have hσ := p.σ_pos
  have hμ := p.μ_pos
  have hβ := p.β_pos
  have h0 := p.pIn_nonneg
  have h1 := p.pIn_le_one
  have hs : (0 : ℝ) ≤ x.s := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ x.i := Nat.cast_nonneg _
  have hdiv (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / (a + b) := by positivity
  have hpair (m : ℕ) : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rcases m with _ | m
    · simp
    · push_cast
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      rw [show ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 = ((m : ℝ) + 1) * m / 2 by ring]
      positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsi : 0 ≤ p.μ * N * p.pIn := by positivity
  cases e
  · simp only [eventRate]
    have : 0 ≤ p.μ * N * (1 - p.pIn) := mul_nonneg (by positivity) (by linarith)
    split_ifs <;> positivity
  · exact mul_nonneg hsi (hdiv _ _ hs hi)
  · have := hdiv (x.i : ℝ) (x.s : ℝ) hi hs
    rw [add_comm] at this
    exact mul_nonneg hsi this
  all_goals first
    | (simp only [eventRate]; positivity)
    | (simp only [eventRate]; exact mul_nonneg (by positivity) (hpair _))

/-- **Law of the steps driving the epidemic chain.** The law of the i.i.d. steps of the
jump-chain and holding-time construction (`JumpHold.inputMeasure`) of the chain with event rates
`eventRate` and successors `eventSucc`, for the expected population size `N`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (the Markov chain of the
model); J. R. Norris, *Markov Chains* (1997), §2.6. -/
noncomputable def inputMeasure (N : ℕ) : Measure (ℕ → (State → State) × ℝ) :=
  JumpHold.inputMeasure
    (EventJumpHold.jumpPMF (p.eventRate N) eventSucc (p.eventRate_nonneg N))

/-- **The epidemic path.** The state at time `t` of the chain started at `x₀`, driven by the steps
`ω`: the jump-chain and holding-time path with the holding rate of the event rates. Times
`t < 0`, and times at or after an explosion of the step sequence (which has probability `0` for
this chain, but is not shown here), give `x₀`.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2. -/
noncomputable def stateAt (N : ℕ) (x₀ : State) (ω : ℕ → (State → State) × ℝ) (t : ℝ) : State :=
  JumpHold.path (EventJumpHold.holdRate (p.eventRate N)) x₀ ω t

/-- **Stationary partnership configurations.** A probability distribution `π` on states supported
on states without infection (no infected individuals, no infected partnerships, nothing created
so far) that satisfies the global balance equations of the chain: for every state `y`, the rate of
entering `y` under `π`, `∑ₓ π x ∑_{e : succ e x = y} rate e x`, equals the rate of leaving it,
`π y · ∑ₑ rate e y` (events that keep the state appear on both sides). These are the global
balance equations of the infection-free partnership network; that a solution is a stationary
distribution of the chain (non-explosion is not shown here) is not part of this definition.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (the infection is
introduced when the distribution of the configuration of the network is stationary). -/
def IsNetworkStationary (N : ℕ) (π : PMF State) : Prop :=
  (∀ x, π x ≠ 0 → x.i = 0 ∧ x.si = 0 ∧ x.ii = 0 ∧ x.created = 0) ∧
    ∀ y, ∑' x, (π x).toReal *
        (∑ e ∈ Finset.univ.filter (fun e => eventSucc e x = y), p.eventRate N e x) =
      (π y).toReal * EventJumpHold.totalRate (p.eventRate N) y

end Parameters

/-- **Infecting one individual without a partner.** If some susceptible individual has no partner,
one such individual becomes infected, and the count of created free binding sites of infected
individuals rises by one; otherwise the state is unchanged.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (the infection is introduced
by a single infectious individual) and Section 3.2 (an infected individual with a free binding
site). -/
def seedInfection (x : State) : State :=
  if 0 < x.s then { x with s := x.s - 1, i := x.i + 1, created := x.created + 1 } else x

/-- **The fraction of free binding sites.** With one binding site per individual, the free sites
are the `x.s + x.i` individuals without a partner among `x.s + x.i + 2 (x.ss + x.si + x.ii)`
individuals; it is `0` for the empty population.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (`F(t)`). -/
noncomputable def State.freeSiteFraction (x : State) : ℝ :=
  ((x.s : ℝ) + x.i) / ((x.s : ℝ) + x.i + 2 * ((x.ss : ℝ) + x.si + x.ii))

/-- **The population size.** The number `x.s + x.i + 2 (x.ss + x.si + x.ii)` of individuals.

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 2 (`N*(t)`). -/
def State.population (x : State) : ℕ := x.s + x.i + 2 * (x.ss + x.si + x.ii)

namespace Parameters

variable (p : Parameters)

/-- **Probability that fewer than `K` free binding sites of infected individuals are ever
created.** For an expected population size `N`, a distribution `π` of partnership configurations
and `K : ℕ`: the average over `π` of the probability that the jump chain started from the
configuration with one individual without a partner infected (`seedInfection`) never reaches a
state with `K` or more created free binding sites of infected individuals (`State.created`, the
seeded one included).

Source: A. A. Lashari and P. Trapman, *Branching process approach for epidemics in dynamic
partnership network*, J. Math. Biol. 76(1) (2018) 265–294, Section 3.2: the free binding sites of
infected individuals, each of which the source treats as a new individual of the approximating
branching process when it is created. The counter and this probability are defined here. -/
noncomputable def probFewerThanFreeSites (N : ℕ) (π : PMF State) (K : ℕ) : ℝ :=
  ∑' x, (π x).toReal *
    (p.inputMeasure N).real
      {ω | ∀ n, (ProbabilityTheory.ctmcJumpChain (seedInfection x) ω n).created < K}

end Parameters

end Domains.Biology.Epidemiology.BindingSiteEpidemicProcess
