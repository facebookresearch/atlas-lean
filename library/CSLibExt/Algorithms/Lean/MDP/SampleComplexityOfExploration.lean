/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sample complexity of exploration

A learning algorithm acts forever in a finite Markov decision process with random rewards: at
each time it observes its state, chooses an action using the whole history of states, actions and
rewards seen so far, receives a reward drawn from the reward distribution of its state and action,
and moves to a next state drawn from the transition probabilities. Its sample complexity of
exploration on an infinite run counts the times at which the expected discounted return of
continuing the algorithm after its history is more than `ε` below the optimal value of the current
state. The algorithm is PAC-MDP when, with probability at least `1 - δ`, this count is at most a
fixed polynomial in the number of states, the number of actions, `1 / ε`, `1 / δ` and
`1 / (1 - γ)`.

## Main definitions

* `RewardMDP S A`: a finite Markov decision process with reward distributions; it extends
  `MDP S A ℝ`, whose reward is the mean of the reward distribution.
* `RewardHistoryPolicy S A`: a learning algorithm with its inputs fixed, viewed as a
  non-stationary randomized policy on histories of states, actions and rewards.
* `RewardMDP.runMeasure M ρ s₀`: the law of the infinite run of `ρ` in `M` from `s₀`.
* `RewardMDP.continuationValue M γ ρ t h`: the expected discounted return of continuing `ρ` after
  the history `h` up to time `t`.
* `RewardMDP.sampleComplexity M γ hγ0 hγ1 ρ ε`: the sample complexity of exploration, a function
  from runs to `ℕ∞`.
* `IsPACMDP alg`: the learning algorithm `alg` is PAC-MDP.

## Main statements

* `RewardMDP.condExp_discountedReturn_ae_eq_continuationValue`: for `0 ≤ γ < 1`, on the run, the
  conditional expectation of the discounted return from time `t` given the history up to time `t`
  is, almost surely, the continuation value at that history.
* `RewardMDP.continuationValue_eq_policyValue`: for `0 ≤ γ < 1`, an algorithm that plays a
  deterministic stationary policy `σ` has, after every history, the value of `σ` at the current
  state as continuation value.
* `RewardMDP.measurable_sampleComplexity`: the sample complexity is a measurable function of the
  run.
* `RewardMDP.exists_one_sub_le_measureReal_sampleComplexity_le`: an almost surely finite sample
  complexity is at most some constant with probability at least `1 - δ`, for every `δ > 0`.
* `RewardMDP.sampleComplexity_eq_zero_of_policyValue_eq`: an algorithm that plays an optimal
  deterministic stationary policy has sample complexity `0` on every run, for every `ε ≥ 0`.
* `exists_sampleComplexity_eq_top`: an example, with discount `1/2` and `ε = 1`, whose sample
  complexity is infinite on every run.

## Implementation notes

* A run is a function on `ℕ` whose value at `0` is the start state `s₀` and whose value at
  `t + 1` is the triple `(a_t, r_t, s_{t+1})` (`RunPoint`); a history up to time `t` is the
  restriction of a run to `{0, …, t}`. The law of the run is Mathlib's Ionescu–Tulcea trajectory
  measure (`ProbabilityTheory.Kernel.trajMeasure`), following `HistoryPolicy.trajectoryMeasure`
  (`HistoryPolicyTrajectory.lean`), and the law of the run continued after a history is the
  trajectory kernel (`ProbabilityTheory.Kernel.traj`) at that history. The continuation value is
  defined after every history, not only almost surely.
* `HistoryPolicy` and its histories `History` record no rewards, and its action laws are
  probability mass functions given for each history. The histories here record real rewards, and
  the action laws of an algorithm form Markov kernels, measurable in the history.
* The source draws the reward from the reward distribution `𝓡(s, a)` and the next state from
  `T(s, a)` (Section 1.2, p. 2416); the run here draws them independently given the state and the
  action.
* `RewardMDP.outcomeKernel`, the joint law of the reward and the next state, is the Markov kernel
  that `RewardTransitionKernel.toKernel` (`RewardTransitionKernel.lean`) builds from the
  reward–transition kernel whose law at `(s, a)` is the product of `𝓡(s, a)` and `T(· | s, a)`.
  A `RewardTransitionKernel` takes a joint law of the reward and the next state at each pair,
  while `RewardMDP` keeps the source's separate `T` and `𝓡` on `MDP`, with rewards in `[0, 1]`
  and the reward of `MDP` equal to the mean of `𝓡`.
* Algorithms are randomized: Markov kernels from histories, which record real rewards, to actions.
  A deterministic algorithm of the source (Section 1.5, p. 2418) whose actions depend measurably
  on the history is one whose action laws are point masses.
* `IsPACMDP` takes the states `Fin S` and the actions `Fin A` with `A ≥ 1`, an algorithm that
  receives the numbers of states and of actions, and one polynomial for all finite Markov decision
  processes, discounts, accuracies, confidences and start states. The source states Definition 2
  with a polynomial for given `ε` and `δ` (Section 1.5, p. 2418); its Theorems 11 and 16 bound
  the count by one expression for every MDP (pp. 2429, 2432–2433).
* Scope: the module defines the PAC-MDP property, not the source's efficient PAC-MDP algorithms,
  which in addition have, with probability at least `1 - δ`, their per-timestep computation and
  their space below a polynomial in the number of states, the number of actions, `1 / ε`, `1 / δ`
  and `1 / (1 - γ)` (Definition 2, p. 2418).
* The run law, the values and the count take σ-algebras on the states and actions in which
  singletons are measurable (`RewardHistoryPolicy` takes any σ-algebras); on finite types these
  are the discrete σ-algebras.

## References

* [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC
  Analysis*][strehl2009pac]: Section 1.2 (pp. 2416–2417: the finite MDP, the learning problem and
  the values of non-stationary policies after a partial path) and Section 1.5 (pp. 2417–2419:
  algorithms as non-stationary policies, Definitions 1 and 2, and the discussion of the
  definition, which places no limit on when or how badly the algorithm acts on the counted
  timesteps) (not read; unverified).
* The ATLAS roadmap page *Sample complexity of exploration*: the form of `IsPACMDP` with one
  polynomial, and the statements of `RewardMDP.measurable_sampleComplexity`,
  `RewardMDP.exists_one_sub_le_measureReal_sampleComplexity_le` and
  `exists_sampleComplexity_eq_top`.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

-- The point at time `n` of a run of a learning algorithm: the start state at time `0`, and at
-- time `n + 1` the action taken at time `n`, the reward received for it and the state reached.
-- Written in the style of `History` of `HistoryPolicy.lean`.
@[nolint docBlame]
abbrev RunPoint (S A : Type u) : ℕ → Type u
  | 0 => S
  | _ + 1 => A × ℝ × S

namespace RunPoint

variable {S A : Type u}

instance instMeasurableSpace [MeasurableSpace S] [MeasurableSpace A] :
    (n : ℕ) → MeasurableSpace (RunPoint S A n)
  | 0 => ‹MeasurableSpace S›
  | _ + 1 => inferInstanceAs (MeasurableSpace (A × ℝ × S))

-- The state at time `n`; defined like `History.last` of `HistoryPolicy.lean`.
@[nolint docBlame]
def state : (n : ℕ) → RunPoint S A n → S
  | 0, s => s
  | _ + 1, x => x.2.2

-- The last state of a history up to time `t`.
@[nolint docBlame]
def lastState (t : ℕ) (x : Π i : Iic t, RunPoint S A i) : S :=
  state t (x ⟨t, mem_Iic.2 le_rfl⟩)

-- The reward received at time `n`, recorded in the point at time `n + 1`.
@[nolint docBlame]
def rewardAt (n : ℕ) (ω : Π m, RunPoint S A m) : ℝ :=
  (ω (n + 1)).2.1

-- Unfolds `state` at time `0`.
theorem state_zero (s : S) : state (A := A) 0 s = s := by
  rw [state]

-- Unfolds `state` at time `n + 1`.
theorem state_succ (n : ℕ) (x : A × ℝ × S) : state (S := S) (A := A) (n + 1) x = x.2.2 := by
  rw [state]

-- Unfolds `lastState`.
theorem lastState_def (t : ℕ) (x : Π i : Iic t, RunPoint S A i) :
    lastState t x = state t (x ⟨t, mem_Iic.2 le_rfl⟩) := by
  rw [lastState]

-- Unfolds `rewardAt`.
theorem rewardAt_def (n : ℕ) (ω : Π m, RunPoint S A m) : rewardAt n ω = (ω (n + 1)).2.1 := by
  rw [rewardAt]

variable [MeasurableSpace S] [MeasurableSpace A]

theorem measurable_state (n : ℕ) : Measurable (state (S := S) (A := A) n) := by
  cases n with
  | zero => exact measurable_id
  | succ n => exact measurable_snd.comp measurable_snd

theorem measurable_lastState (t : ℕ) : Measurable (lastState (S := S) (A := A) t) :=
  (measurable_state t).comp (measurable_pi_apply _)

/-- **The reward at a given time is a measurable function of the run.** For any σ-algebras on
the states and the actions and every time $n$, the reward $r_n$ received at time $n$, as a
function of a run, is measurable for the product σ-algebra on runs.

Source: corollary of Mathlib's `measurable_pi_apply`
(`Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean:608`): it is the projection
`(measurable_pi_apply (n + 1)).snd.fst`. -/
theorem measurable_rewardAt (n : ℕ) : Measurable (rewardAt (S := S) (A := A) n) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (n + 1)))

end RunPoint

/-- **Finite Markov decision process with reward distributions.** Let $S$ be a finite set of
states and $A$ a set of actions. A Markov decision process with reward distributions on $S$ and
$A$ consists of transition probabilities $T(s' \mid s, a)$, nonnegative and with
$\sum_{s'} T(s' \mid s, a) = 1$ for every state $s$ and action $a$, and, for every state $s$ and
action $a$, a probability measure $\mathcal R(s, a)$ on the Borel sets of $\mathbb R$, the
reward distribution, under which the reward lies in $[0, 1]$ almost surely. Its mean reward is
$R(s, a) = \int r \, \mathcal R(s, a)(dr)$, the reward of the underlying Markov decision process
with transition probabilities $T$.

Source: introduced here, for the finite MDPs $\langle S, A, T, \mathcal R, \gamma \rangle$ of
[A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*
(Section 1.2, p. 2416) (not read; unverified)][strehl2009pac], which are defined there with a finite
set of actions, a discount factor $0 \le \gamma < 1$ in the tuple, $R(s, a)$ the expectation of
$\mathcal R(s, a)$, and rewards in $[0, 1]$. -/
structure RewardMDP (S A : Type u) [Fintype S] extends MDP S A ℝ where
  /-- The transition probabilities are nonnegative and sum to `1` over the next state. -/
  stochastic : toMDP.Stochastic
  /-- The law `𝓡(s, a)` of the reward received for action `a` in state `s`. -/
  rewardLaw : S → A → Measure ℝ
  /-- Each reward law is a probability measure. -/
  isProbabilityMeasure_rewardLaw (s : S) (a : A) : IsProbabilityMeasure (rewardLaw s a)
  /-- Rewards lie in `[0, 1]` almost surely. -/
  ae_mem_Icc_rewardLaw (s : S) (a : A) : ∀ᵐ r ∂rewardLaw s a, r ∈ Set.Icc (0 : ℝ) 1
  /-- The reward of the Markov decision process is the mean of the reward law. -/
  integral_rewardLaw (s : S) (a : A) : ∫ r, r ∂rewardLaw s a = reward s a

namespace RewardMDP

attribute [instance] isProbabilityMeasure_rewardLaw

variable {S A : Type u} [Fintype S] (M : RewardMDP S A)

-- The law of the next state after action `a` in state `s`.
@[nolint docBlame]
noncomputable def transitionPMF (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' => ENNReal.ofReal (M.prob s a s')) <| by
    have hrow := congrArg ENNReal.ofReal (M.stochastic.2 s a)
    rwa [ENNReal.ofReal_sum_of_nonneg fun s' _ => M.stochastic.1 s a s', ENNReal.ofReal_one]
      at hrow

-- Evaluates `transitionPMF`.
theorem transitionPMF_apply (s : S) (a : A) (s' : S) :
    M.transitionPMF s a s' = ENNReal.ofReal (M.prob s a s') := by
  rw [transitionPMF, PMF.ofFintype_apply]

private theorem reward_mem_Icc (s : S) (a : A) : M.reward s a ∈ Set.Icc (0 : ℝ) 1 := by
  have h := M.ae_mem_Icc_rewardLaw s a
  rw [← M.integral_rewardLaw]
  refine (convex_Icc 0 1).integral_mem isClosed_Icc h
    (Integrable.of_bound measurable_id.aestronglyMeasurable 1 (h.mono fun r hr => ?_))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hr.1, hr.2]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Countable A]

-- The joint law of the reward and the next state after action `a` in state `s`: the reward is
-- drawn from `𝓡(s, a)` and, independently, the next state from `T(· | s, a)`.
@[nolint docBlame]
noncomputable def outcomeKernel : Kernel (S × A) (ℝ × S) :=
  Kernel.ofFunOfCountable fun p => (M.rewardLaw p.1 p.2).prod (M.transitionPMF p.1 p.2).toMeasure

/-- **The outcome law is a Markov kernel.** Let $M$ be a finite Markov decision process with
reward distributions, on a finite set of states and a countable set of actions whose σ-algebras
make singletons measurable. For every state $s$ and action $a$, the joint law of the reward and
the next state after $a$ in $s$, the product of the reward distribution $\mathcal R(s, a)$ and
the next-state distribution $T(\cdot \mid s, a)$, is a probability measure.

Source: corollary of Mathlib's `MeasureTheory.Measure.prod.instIsProbabilityMeasure`
(`Mathlib/MeasureTheory/Measure/Prod.lean:329`), applied at each state and action. -/
instance instIsMarkovKernelOutcomeKernel : IsMarkovKernel M.outcomeKernel :=
  ⟨fun p => by
    change IsProbabilityMeasure ((M.rewardLaw p.1 p.2).prod (M.transitionPMF p.1 p.2).toMeasure)
    infer_instance⟩

-- Evaluates `outcomeKernel`.
theorem outcomeKernel_apply (p : S × A) :
    M.outcomeKernel p = (M.rewardLaw p.1 p.2).prod (M.transitionPMF p.1 p.2).toMeasure := by
  rw [outcomeKernel]
  rfl

-- The reward lies outside `[0, 1]` with probability `0`.
private theorem outcomeKernel_reward_not_mem_Icc (p : S × A) :
    M.outcomeKernel p {c | c.1 ∉ Set.Icc (0 : ℝ) 1} = 0 := by
  have hset : {c : ℝ × S | c.1 ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
    ext c
    simp
  have h := M.ae_mem_Icc_rewardLaw p.1 p.2
  rw [ae_iff] at h
  rw [outcomeKernel_apply, hset, Measure.prod_prod,
    show (Set.Icc (0 : ℝ) 1)ᶜ = {r | ¬r ∈ Set.Icc (0 : ℝ) 1} from rfl, h, zero_mul]

-- The mean of the reward is the reward of the Markov decision process.
private theorem integral_fst_outcomeKernel (p : S × A) :
    ∫ c, c.1 ∂M.outcomeKernel p = M.reward p.1 p.2 := by
  rw [outcomeKernel_apply, integral_fun_fst (fun r : ℝ => r), probReal_univ, one_smul,
    M.integral_rewardLaw]

-- The mean of a function of the next state is its average against the transition probabilities.
private theorem integral_snd_outcomeKernel (p : S × A) (g : S → ℝ) :
    ∫ c, g c.2 ∂M.outcomeKernel p = ∑ s', M.prob p.1 p.2 s' * g s' := by
  rw [outcomeKernel_apply, integral_fun_snd g, probReal_univ, one_smul, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [transitionPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (M.stochastic.1 _ _ _),
    smul_eq_mul]

end RewardMDP

/-- **Learning algorithm as a non-stationary policy.** Let $S$ and $A$ be sets of states and
actions, each with a σ-algebra, and give $\mathbb R$ its Borel sets. A history up to time $t$ is a
sequence $h_t = (s_0, a_0, r_0, s_1, \dots, a_{t-1}, r_{t-1}, s_t)$ of states $s_i$, actions $a_i$
and real rewards $r_i$, with the product σ-algebra. A learning algorithm with its inputs fixed,
viewed as a non-stationary randomized policy, gives for every time $t$ a Markov kernel from the
histories up to time $t$ to the actions: the law of the action $a_t$ that it takes after $h_t$.

In Lean a history up to time $t$ is a function on $\{0, \dots, t\}$ whose value at $0$ is $s_0$
and whose value at $i + 1$ is $(a_i, r_i, s_{i+1})$.

Source: introduced here, for the algorithms of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 1.5, p. 2418)
(not read; unverified)][strehl2009pac], which are viewed there as non-stationary policies that take
their actual history as input and output an action, the policy $\mathcal A_t$ of an algorithm
$\mathcal A$ at time $t$ being a map from future paths, made of states, actions and rewards in
$[0, 1]$ followed by a state, to actions. -/
structure RewardHistoryPolicy (S A : Type u) [MeasurableSpace S] [MeasurableSpace A] where
  /-- The law of the action at time `t` given the history up to time `t`. -/
  actionKernel (t : ℕ) : Kernel (Π i : Iic t, RunPoint S A i) A
  /-- Each action law is a probability measure. -/
  isMarkovKernel_actionKernel (t : ℕ) : IsMarkovKernel (actionKernel t)

attribute [instance] RewardHistoryPolicy.isMarkovKernel_actionKernel

namespace RewardMDP

section Run

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

-- The law of the point at time `t + 1` given the history up to time `t`: the algorithm draws the
-- action, then the reward and the next state are drawn for that action at the last state.
@[nolint docBlame]
noncomputable def stepKernel (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (t : ℕ) :
    Kernel (Π i : Iic t, RunPoint S A i) (RunPoint S A (t + 1)) :=
  ρ.actionKernel t ⊗ₖ M.outcomeKernel.comap (fun p => (RunPoint.lastState t p.1, p.2))
    (((RunPoint.measurable_lastState t).comp measurable_fst).prodMk measurable_snd)

-- Unfolds `stepKernel`.
theorem stepKernel_def (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (t : ℕ) :
    M.stepKernel ρ t = ρ.actionKernel t ⊗ₖ M.outcomeKernel.comap
      (fun p => (RunPoint.lastState t p.1, p.2))
      (((RunPoint.measurable_lastState t).comp measurable_fst).prodMk measurable_snd) := by
  rw [stepKernel]

/-- **The step law of a run is a Markov kernel.** Let $M$ be a finite Markov decision process with
reward distributions, on a finite set of states and a countable set of actions whose σ-algebras
make singletons measurable, let $\mathcal A$ be a learning algorithm, viewed as a non-stationary
randomized policy, and let $t$ be a time. After every history up to time $t$, the law of the
action, the reward and the next state at time $t$, in which the action is drawn from the law that
$\mathcal A$ gives after the history and then the reward and the next state are drawn for that
action at the last state, is a probability measure.

Source: corollary of Mathlib's `ProbabilityTheory.Kernel.IsMarkovKernel.compProd`
(`Mathlib/Probability/Kernel/Composition/CompProd.lean:430`), for the action law of $\mathcal A$
at time $t$ composed with the outcome law of $M$. -/
instance instIsMarkovKernelStepKernel (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (t : ℕ) :
    IsMarkovKernel (M.stepKernel ρ t) :=
  Kernel.IsMarkovKernel.compProd (ρ.actionKernel t) _

/-- **Law of the run of a learning algorithm.** Let $M$ be a finite Markov decision process with
reward distributions $\mathcal R(s, a)$ and transition probabilities $T(\cdot \mid s, a)$, on a
finite set of states and a countable set of actions whose σ-algebras make singletons measurable,
let $\mathcal A$ be a learning algorithm, viewed as a non-stationary randomized policy, and let
$s_0$ be a state. The run of $\mathcal A$ in $M$ from $s_0$ is the infinite sequence
$(s_0, a_0, r_0, s_1, a_1, r_1, \dots)$ in which, at every time $t$, the action $a_t$ is drawn
from the law that $\mathcal A$ gives after the history $(s_0, a_0, r_0, \dots, s_t)$, and then
the reward $r_t$ is drawn from $\mathcal R(s_t, a_t)$ and, independently, the next state $s_{t+1}$
from $T(\cdot \mid s_t, a_t)$. Its law is the probability measure on such sequences given by the
Ionescu–Tulcea theorem for these step laws.

In Lean a run is a function on $\mathbb N$ whose value at $0$ is $s_0$ and whose value at $t + 1$
is $(a_t, r_t, s_{t+1})$, with the product σ-algebra.

Source: introduced here, for the learning problem of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 1.2, p. 2416)
(not read; unverified)][strehl2009pac], where the agent, told its state $s$, chooses an action $a$,
receives a reward drawn from $\mathcal R(s, a)$ and moves to a next state drawn from $T(s, a)$,
forever, from a first state that may be chosen arbitrarily; the source gives the laws of the reward
and of the next state separately, and defines the policy of an algorithm at each time as a map from
future paths to actions (Section 1.5, p. 2418). -/
noncomputable def runMeasure (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) :
    Measure (Π n, RunPoint S A n) :=
  Kernel.trajMeasure (X := RunPoint S A) (Measure.dirac s₀) (M.stepKernel ρ)

-- Unfolds `runMeasure`.
theorem runMeasure_def (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) :
    M.runMeasure ρ s₀ =
      Kernel.trajMeasure (X := RunPoint S A) (Measure.dirac s₀) (M.stepKernel ρ) := by
  rw [runMeasure]

/-- **The law of a run is a probability measure.** Let $M$ be a finite Markov decision process
with reward distributions, on a finite set of states and a countable set of actions whose
σ-algebras make singletons measurable, let $\mathcal A$ be a learning algorithm, viewed as a
non-stationary randomized policy, and let $s_0$ be a state. The law of the run of $\mathcal A$ in
$M$ from $s_0$ is a probability measure.

Source: corollary of Mathlib's `ProbabilityTheory.Kernel.instIsProbabilityMeasureForallTrajMeasure`
(`Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean:770`), for the trajectory measure of the step
laws from the point mass at $s_0$. -/
instance instIsProbabilityMeasureRunMeasure (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A)
    (s₀ : S) : IsProbabilityMeasure (M.runMeasure ρ s₀) := by
  unfold runMeasure
  infer_instance

/-- **Value of continuing a learning algorithm after a history.** Let $M$ be a finite Markov
decision process with reward distributions, on a finite set of states and a countable set of
actions whose σ-algebras make singletons measurable, let $\mathcal A$ be a learning algorithm,
viewed as a non-stationary randomized policy, let $\gamma$ be a real number and let
$h_t = (s_0, a_0, r_0, \dots, s_t)$ be a history up to time $t$. The value of continuing
$\mathcal A$ after $h_t$ is the expected discounted return

$$V^{\mathcal A_t}(h_t) = \mathbb E\Bigl[\sum_{k \ge 0} \gamma^k r_{t+k}\Bigr]$$

under the law of the run of $\mathcal A$ in $M$ continued after $h_t$: the run whose history up to
time $t$ is $h_t$ and whose later actions, rewards and states are drawn as in the run of
$\mathcal A$ in $M$ (the Ionescu–Tulcea kernel of the step laws at $h_t$). A series that does not
converge absolutely is read as $0$, and the expectation is the Bochner integral, $0$ for a
function that is not integrable.

Source: introduced here, for the values of non-stationary policies of [A. L. Strehl, L. Li and
M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 1.2, p. 2417;
Definition 1, Section 1.5, p. 2418) (not read; unverified)][strehl2009pac], where the value of a
non-stationary policy after a partial path $c_t = (s_1, a_1, r_1, \dots, s_t)$ is the expectation of
$\sum_{j \ge 0} \gamma^j r_{t+j}$ given $c_t$, over the infinite paths the agent may follow in the
future, $V^{\mathcal A_t}(s_t)$ is this value for the policy $\mathcal A_t$ of an algorithm at time
$t$, a map from future paths to actions (Section 1.5, p. 2418), and $0 \le \gamma < 1$ (Section 1.2,
p. 2416). -/
noncomputable def continuationValue (M : RewardMDP S A) (γ : ℝ) (ρ : RewardHistoryPolicy S A)
    (t : ℕ) (x : Π i : Iic t, RunPoint S A i) : ℝ :=
  ∫ ω, ∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω ∂Kernel.traj (M.stepKernel ρ) t x

-- Unfolds `continuationValue`.
theorem continuationValue_def (M : RewardMDP S A) (γ : ℝ) (ρ : RewardHistoryPolicy S A) (t : ℕ)
    (x : Π i : Iic t, RunPoint S A i) :
    M.continuationValue γ ρ t x =
      ∫ ω, ∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω ∂Kernel.traj (M.stepKernel ρ) t x := by
  rw [continuationValue]

end Run

section SampleComplexity

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **Sample complexity of exploration of a learning algorithm on a run.** Let $M$ be a finite
Markov decision process with reward distributions, on a finite set of states and a finite nonempty
set of actions whose σ-algebras make singletons measurable, let $0 \le \gamma < 1$, let $V^*$ be
the optimal value with discount $\gamma$ of the Markov decision process with the mean rewards
$R(s, a)$ and the transition probabilities $T(s' \mid s, a)$ of $M$, the unique function on the
states with
$V^*(s) = \max_a \bigl(R(s, a) + \gamma \sum_{s'} T(s' \mid s, a) \, V^*(s')\bigr)$ for every
state $s$, let $\mathcal A$ be a learning algorithm, viewed as a non-stationary randomized
policy, and let $\varepsilon$ be a real number. For a run
$c = (s_0, a_0, r_0, s_1, a_1, r_1, \dots)$, the sample complexity of exploration of
$\mathcal A$ on $c$ is the number of times $t \ge 0$ with

$$V^{\mathcal A_t}(h_t) < V^*(s_t) - \varepsilon,$$

a natural number or $\infty$, where $h_t = (s_0, a_0, r_0, \dots, s_t)$ is the history of $c$ up
to time $t$ and $V^{\mathcal A_t}(h_t) = \mathbb E[\sum_{k \ge 0} \gamma^k r_{t+k}]$ is the
expected discounted return of continuing $\mathcal A$ in $M$ after $h_t$.

Source: introduced here, for the sample complexity of exploration of [A. L. Strehl, L. Li and
M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis* (Definition 1, Section 1.5,
p. 2418) (not read; unverified)][strehl2009pac], which counts, for $\varepsilon > 0$, the timesteps
$t$ at which the policy $\mathcal A_t$ of the algorithm at time $t$ satisfies
$V^{\mathcal A_t}(s_t) < V^*(s_t) - \varepsilon$ on a random path of the algorithm in the MDP; there
an algorithm takes its actual history as input, and its policy at time $t$ is a map from future
paths, made of states, actions and rewards in $[0, 1]$ followed by a state, to actions (Section 1.5,
p. 2418). -/
noncomputable def sampleComplexity (M : RewardMDP S A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : RewardHistoryPolicy S A) (ε : ℝ) (ω : Π n, RunPoint S A n) : ℕ∞ :=
  {t : ℕ | M.continuationValue γ ρ t (frestrictLe t ω) <
    optimalValue M.toMDP γ M.stochastic hγ0 hγ1 (RunPoint.state t (ω t)) - ε}.encard

-- Unfolds `sampleComplexity`.
theorem sampleComplexity_def (M : RewardMDP S A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : RewardHistoryPolicy S A) (ε : ℝ) (ω : Π n, RunPoint S A n) :
    M.sampleComplexity γ hγ0 hγ1 ρ ε ω = {t : ℕ | M.continuationValue γ ρ t (frestrictLe t ω) <
      optimalValue M.toMDP γ M.stochastic hγ0 hγ1 (RunPoint.state t (ω t)) - ε}.encard := by
  rw [sampleComplexity]

end SampleComplexity

end RewardMDP

/-- **PAC-MDP learning algorithm.** A learning algorithm receives the number $S$ of states, the
number $A \ge 1$ of actions, a discount factor $\gamma$, an accuracy $\varepsilon$ and a confidence
parameter $\delta$, and with these inputs it is a non-stationary randomized policy on the states
$\{0, \dots, S - 1\}$ and the actions $\{0, \dots, A - 1\}$: for every time $t$, a Markov kernel
that gives the law of the action at time $t$ after each history of states, actions and real
rewards up to time $t$. It is PAC-MDP when there is a polynomial $p$ in five variables with real
coefficients such that, for all $S$ and $A \ge 1$, every finite Markov decision process $M$ on
these states and actions, with transition probabilities $T(s' \mid s, a)$ and reward
distributions supported in $[0, 1]$ with means $R(s, a)$, every $0 \le \gamma < 1$, every
$\varepsilon > 0$, every $0 < \delta < 1$ and every start state $s_0$, the following holds with
probability at least $1 - \delta$ on the run in $M$ from $s_0$ of the algorithm with inputs
$S, A, \gamma, \varepsilon, \delta$: its sample complexity of exploration, the number of times
$t \ge 0$ at which the expected discounted return $\mathbb E[\sum_{k \ge 0} \gamma^k r_{t+k}]$
of continuing the algorithm after its history up to time $t$ is less than
$V^*(s_t) - \varepsilon$, is a natural number at most
$p(S, A, 1/\varepsilon, 1/\delta, 1/(1 - \gamma))$. Here $s_t$ and $r_t$ are the state and the
reward at time $t$, and $V^*$ is the optimal value with discount $\gamma$ of the Markov decision
process with the rewards $R(s, a)$ and the transition probabilities $T(s' \mid s, a)$.

Source: introduced here, for the PAC-MDP algorithms of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 1.2, p. 2416; Section 1.5,
pp. 2417–2418) (not read; unverified)][strehl2009pac], where the learner receives $S$, $A$ and
$\gamma$ (p. 2416), the algorithm receives $\varepsilon$ and $\delta$ (p. 2417), and the policy of
an algorithm at time $t$ is a map from future paths, made of states, actions and rewards in $[0, 1]$
followed by a state, to actions (p. 2418). There an algorithm is efficient PAC-MDP when, for every
$\varepsilon > 0$ and $0 < \delta < 1$, its per-timestep computational complexity, its space
complexity and its sample complexity are below some polynomial in
$(S, A, 1/\varepsilon, 1/\delta, 1/(1 - \gamma))$ with probability at least $1 - \delta$, and
PAC-MDP when the computational complexity requirement is dropped (Definition 2, p. 2418); the remark
after Definition 2 asks a PAC-MDP algorithm to act non-$\varepsilon$-optimally on no more than
polynomially many timesteps, without limits on when it does so or how poorly (p. 2418). Definition 2
places the polynomial after $\varepsilon$ and $\delta$; Theorems 11 and 16 bound the count by one
expression valid for every MDP (pp. 2429, 2432–2433). The form with one polynomial for every finite
Markov decision process with its discount, every start state, every $\varepsilon > 0$ and every
$0 < \delta < 1$ is that of the ATLAS roadmap page *Sample complexity of exploration*. -/
def IsPACMDP (alg : (n m : ℕ) → [NeZero m] → ℝ → ℝ → ℝ → RewardHistoryPolicy (Fin n) (Fin m)) :
    Prop :=
  ∃ p : MvPolynomial (Fin 5) ℝ, ∀ (n m : ℕ) [NeZero m] (M : RewardMDP (Fin n) (Fin m)) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 → ∀ s₀ : Fin n,
      1 - δ ≤ (M.runMeasure (alg n m γ ε δ) s₀).real
        {ω | ∃ k : ℕ, M.sampleComplexity γ hγ0 hγ1 (alg n m γ ε δ) ε ω = k ∧
          (k : ℝ) ≤ MvPolynomial.eval ![(n : ℝ), (m : ℝ), 1 / ε, 1 / δ, 1 / (1 - γ)] p}

-- Unfolds `IsPACMDP`.
theorem isPACMDP_iff
    (alg : (n m : ℕ) → [NeZero m] → ℝ → ℝ → ℝ → RewardHistoryPolicy (Fin n) (Fin m)) :
    IsPACMDP alg ↔ ∃ p : MvPolynomial (Fin 5) ℝ, ∀ (n m : ℕ) [NeZero m]
      (M : RewardMDP (Fin n) (Fin m)) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε δ : ℝ),
      0 < ε → 0 < δ → δ < 1 → ∀ s₀ : Fin n,
        1 - δ ≤ (M.runMeasure (alg n m γ ε δ) s₀).real
          {ω | ∃ k : ℕ, M.sampleComplexity γ hγ0 hγ1 (alg n m γ ε δ) ε ω = k ∧
            (k : ℝ) ≤ MvPolynomial.eval ![(n : ℝ), (m : ℝ), 1 / ε, 1 / δ, 1 / (1 - γ)] p} := by
  rw [IsPACMDP]

namespace RewardMDP

/-! ## Rewards along a run -/

section Rewards

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
  (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A)

-- Under each step law, the reward lies outside `[0, 1]` with probability `0`.
private theorem stepKernel_reward_not_mem_Icc (t : ℕ) (x : Π i : Iic t, RunPoint S A i) :
    M.stepKernel ρ t x {z | z.2.1 ∉ Set.Icc (0 : ℝ) 1} = 0 := by
  have hB : MeasurableSet {z : A × ℝ × S | z.2.1 ∉ Set.Icc (0 : ℝ) 1} :=
    (measurable_fst.comp measurable_snd) measurableSet_Icc.compl
  rw [stepKernel, Kernel.compProd_apply hB]
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [Kernel.comap_apply]
  exact M.outcomeKernel_reward_not_mem_Icc _

-- When the algorithm is continued after a history up to time `m`, the reward received at any
-- time `n ≥ m` lies in `[0, 1]` almost surely.
private theorem ae_rewardAt_mem_Icc {m n : ℕ} (hmn : m ≤ n) (x : Π i : Iic m, RunPoint S A i) :
    ∀ᵐ ω ∂Kernel.traj (M.stepKernel ρ) m x, RunPoint.rewardAt n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hB : MeasurableSet {z : RunPoint S A (n + 1) | z.2.1 ∉ Set.Icc (0 : ℝ) 1} :=
    (measurable_fst.comp measurable_snd) measurableSet_Icc.compl
  have hset : {ω : Π k, RunPoint S A k | ¬RunPoint.rewardAt n ω ∈ Set.Icc (0 : ℝ) 1} =
      (fun ω => ω (n + 1)) ⁻¹' {z : RunPoint S A (n + 1) | z.2.1 ∉ Set.Icc (0 : ℝ) 1} :=
    rfl
  rw [hset, ← Kernel.traj_comp_partialTraj hmn,
    Kernel.comp_apply' _ _ _ (hB.preimage (measurable_pi_apply _))]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  rw [← Measure.map_apply (measurable_pi_apply _) hB, ← Kernel.map_apply _ (measurable_pi_apply _),
    Kernel.map_traj_succ_self]
  exact stepKernel_reward_not_mem_Icc M ρ n y

private theorem integrable_rewardAt {m n : ℕ} (hmn : m ≤ n) (x : Π i : Iic m, RunPoint S A i) :
    Integrable (RunPoint.rewardAt n) (Kernel.traj (M.stepKernel ρ) m x) :=
  Integrable.of_bound (RunPoint.measurable_rewardAt n).aestronglyMeasurable 1
    ((ae_rewardAt_mem_Icc M ρ hmn x).mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hω.1, hω.2])

-- The mean of a function of the point at time `n + 1` after a history up to time `n` is its mean
-- under the step law.
private theorem integral_comp_eval_succ (n : ℕ) (y : Π i : Iic n, RunPoint S A i)
    {f : RunPoint S A (n + 1) → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω (n + 1)) ∂Kernel.traj (M.stepKernel ρ) n y = ∫ z, f z ∂M.stepKernel ρ n y := by
  have h := integral_map (μ := Kernel.traj (M.stepKernel ρ) n y)
    (measurable_pi_apply (n + 1)).aemeasurable hf.aestronglyMeasurable
  rw [← h, ← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self]

-- The run started at `s₀` is the continuation of the history made of `s₀` alone.
private theorem runMeasure_eq_traj (s₀ : S) :
    M.runMeasure ρ s₀ =
      Kernel.traj (M.stepKernel ρ) 0 ((MeasurableEquiv.piUnique _).symm s₀) := by
  rw [runMeasure, Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.measurable _),
    Measure.dirac_bind (Kernel.measurable _)]

-- For `0 ≤ γ < 1`, the discounted return from time `t` is integrable when the algorithm is
-- continued after a history up to a time `m ≤ t`; it is bounded by `1 / (1 - γ)`.
private theorem integrable_discountedReturn {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m t : ℕ}
    (hmt : m ≤ t) (x : Π i : Iic m, RunPoint S A i) :
    Integrable (fun ω => ∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω)
      (Kernel.traj (M.stepKernel ρ) m x) := by
  refine Integrable.of_bound (Measurable.tsum fun k =>
    (RunPoint.measurable_rewardAt (t + k)).const_mul _).aestronglyMeasurable (1 - γ)⁻¹ ?_
  have hae : ∀ᵐ ω ∂Kernel.traj (M.stepKernel ρ) m x,
      ∀ k : ℕ, RunPoint.rewardAt (t + k) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun k => ae_rewardAt_mem_Icc M ρ (hmt.trans (Nat.le_add_right t k)) x
  filter_upwards [hae] with ω hω
  have hle (k : ℕ) : ‖γ ^ k * RunPoint.rewardAt (t + k) ω‖ ≤ γ ^ k := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hγ0, Real.norm_of_nonneg (hω k).1]
    exact mul_le_of_le_one_right (pow_nonneg hγ0 k) (hω k).2
  have hgeom := summable_geometric_of_lt_one hγ0 hγ1
  have hs : Summable fun k => ‖γ ^ k * RunPoint.rewardAt (t + k) ω‖ :=
    hgeom.of_nonneg_of_le (fun k => norm_nonneg _) hle
  calc ‖∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω‖
      ≤ ∑' k : ℕ, ‖γ ^ k * RunPoint.rewardAt (t + k) ω‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, γ ^ k := hs.tsum_le_tsum hle hgeom
    _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ0 hγ1

/-- **The continuation value is the conditional expected discounted return.** Let $M$ be a finite
Markov decision process with reward distributions, on a finite set of states and a countable set of
actions whose σ-algebras make singletons measurable, let $\mathcal A$ be a learning algorithm,
viewed as a non-stationary randomized policy, let $0 \le \gamma < 1$, let $s_0$ be a state and
let $t \ge 0$. On the run $(s_0, a_0, r_0, s_1, a_1, r_1, \dots)$ of $\mathcal A$ in $M$ from
$s_0$, the conditional expectation of the discounted return $\sum_{k \ge 0} \gamma^k r_{t+k}$
given the history $h_t = (s_0, a_0, r_0, \dots, s_t)$ up to time $t$ is, almost surely, the value
$V^{\mathcal A_t}(h_t)$ of continuing $\mathcal A$ after $h_t$.

Source: derived here; [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite
MDPs: PAC Analysis* (Section 1.2, p. 2417) (not read; unverified)][strehl2009pac] writes the value
of a non-stationary policy after a partial path $c_t$ as the expectation of
$\sum_{j \ge 0} \gamma^j r_{t+j}$ given $c_t$. -/
theorem condExp_discountedReturn_ae_eq_continuationValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (t : ℕ) :
    (M.runMeasure ρ s₀)[fun ω => ∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω |
        Filtration.piLE t] =ᵐ[M.runMeasure ρ s₀]
      fun ω => M.continuationValue γ ρ t (frestrictLe t ω) := by
  rw [runMeasure_eq_traj]
  exact Kernel.condExp_traj (Nat.zero_le t)
    (integrable_discountedReturn M ρ hγ0 hγ1 (Nat.zero_le t) _)

private theorem measurable_continuationValue (γ : ℝ) (t : ℕ) :
    Measurable (M.continuationValue γ ρ t) := by
  have hF : Measurable fun ω : Π n, RunPoint S A n =>
      ∑' k : ℕ, γ ^ k * RunPoint.rewardAt (t + k) ω :=
    Measurable.tsum fun k => (RunPoint.measurable_rewardAt (t + k)).const_mul _
  exact (hF.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
    |>.measurable

end Rewards

/-! ## Expected rewards of a deterministic stationary policy -/

section StationaryReward

variable {S A : Type u} [Fintype S] (M : RewardMDP S A) (σ : S → A)

-- The expected reward `k` steps after state `s` when `σ` is played: the mean reward of `σ`,
-- averaged `k` times against the transition probabilities of `σ`.
private noncomputable def stationaryReward (k : ℕ) : S → ℝ :=
  (fun V s => ∑ s', M.prob s (σ s) s' * V s')^[k] fun s => M.reward s (σ s)

private theorem stationaryReward_zero (s : S) : stationaryReward M σ 0 s = M.reward s (σ s) :=
  rfl

private theorem stationaryReward_succ (k : ℕ) (s : S) :
    stationaryReward M σ (k + 1) s = ∑ s', M.prob s (σ s) s' * stationaryReward M σ k s' := by
  rw [stationaryReward, Function.iterate_succ_apply']
  rfl

private theorem stationaryReward_mem_Icc (k : ℕ) (s : S) :
    stationaryReward M σ k s ∈ Set.Icc (0 : ℝ) 1 := by
  induction k generalizing s with
  | zero => exact M.reward_mem_Icc s (σ s)
  | succ k ih =>
    rw [stationaryReward_succ]
    constructor
    · exact Finset.sum_nonneg fun s' _ => mul_nonneg (M.stochastic.1 _ _ _) (ih s').1
    · calc ∑ s', M.prob s (σ s) s' * stationaryReward M σ k s' ≤ ∑ s', M.prob s (σ s) s' * 1 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s').2
              (M.stochastic.1 _ _ _)
        _ = 1 := by rw [← Finset.sum_mul, M.stochastic.2, one_mul]

-- The discounted sum of the expected rewards of `σ` solves the Bellman equation of `σ`.
private theorem tsum_stationaryReward_eq_policyValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (fun s => ∑' k : ℕ, γ ^ k * stationaryReward M σ k s) =
      policyValue M.toMDP γ M.stochastic hγ0 hγ1 σ := by
  have hsum (s : S) : Summable fun k : ℕ => γ ^ k * stationaryReward M σ k s := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hγ0 hγ1) fun k => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hγ0,
      Real.norm_of_nonneg (stationaryReward_mem_Icc M σ k s).1]
    exact mul_le_of_le_one_right (pow_nonneg hγ0 k) (stationaryReward_mem_Icc M σ k s).2
  refine eq_policyValue_of_policyBellman_eq M.stochastic hγ0 hγ1 σ (funext fun s => ?_)
  rw [(hsum s).tsum_eq_zero_add]
  simp only [policyBellman, qValue, pow_zero, one_mul, stationaryReward_zero,
    stationaryReward_succ]
  congr 1
  have hterm (k : ℕ) : γ ^ (k + 1) * ∑ s', M.prob s (σ s) s' * stationaryReward M σ k s' =
      γ * ∑ s', M.prob s (σ s) s' * (γ ^ k * stationaryReward M σ k s') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun s' _ => (hsum s').mul_left _]
  simp_rw [tsum_mul_left]

end StationaryReward

/-! ## Algorithms that play a deterministic stationary policy -/

section Stationary

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
  {M : RewardMDP S A} {ρ : RewardHistoryPolicy S A} {σ : S → A}

private theorem stepKernel_apply_of_dirac
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x)))
    (t : ℕ) (x : Π i : Iic t, RunPoint S A i) :
    M.stepKernel ρ t x = (M.outcomeKernel (RunPoint.lastState t x,
      σ (RunPoint.lastState t x))).map (Prod.mk (σ (RunPoint.lastState t x))) := by
  ext s hs
  rw [stepKernel, Kernel.compProd_apply hs, hρ, lintegral_dirac, Kernel.comap_apply,
    Measure.map_apply measurable_prodMk_left hs]

private theorem integral_reward_stepKernel_of_dirac
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x)))
    (t : ℕ) (x : Π i : Iic t, RunPoint S A i) :
    ∫ z, z.2.1 ∂M.stepKernel ρ t x =
      M.reward (RunPoint.lastState t x) (σ (RunPoint.lastState t x)) := by
  rw [stepKernel_apply_of_dirac hρ]
  exact (integral_map (φ := Prod.mk (σ (RunPoint.lastState t x)))
    measurable_prodMk_left.aemeasurable (f := fun z : A × ℝ × S => z.2.1)
    (measurable_fst.comp measurable_snd).aestronglyMeasurable).trans
    (M.integral_fst_outcomeKernel _)

private theorem integral_state_stepKernel_of_dirac
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x)))
    (t : ℕ) (x : Π i : Iic t, RunPoint S A i) (g : S → ℝ) :
    ∫ z, g z.2.2 ∂M.stepKernel ρ t x =
      ∑ s', M.prob (RunPoint.lastState t x) (σ (RunPoint.lastState t x)) s' * g s' := by
  rw [stepKernel_apply_of_dirac hρ]
  exact (integral_map (φ := Prod.mk (σ (RunPoint.lastState t x)))
    measurable_prodMk_left.aemeasurable (f := fun z : A × ℝ × S => g z.2.2)
    ((measurable_of_countable g).comp
      (measurable_snd.comp measurable_snd)).aestronglyMeasurable).trans
    (M.integral_snd_outcomeKernel _ g)

private theorem integral_rewardAt_of_dirac
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x))) (k t : ℕ)
    (x : Π i : Iic t, RunPoint S A i) :
    ∫ ω, RunPoint.rewardAt (t + k) ω ∂Kernel.traj (M.stepKernel ρ) t x =
      stationaryReward M σ k (RunPoint.lastState t x) := by
  induction k generalizing t with
  | zero =>
    rw [add_zero, stationaryReward_zero]
    exact (integral_comp_eval_succ M ρ t x (f := fun z : RunPoint S A (t + 1) => z.2.1)
      (measurable_fst.comp measurable_snd)).trans (integral_reward_stepKernel_of_dirac hρ t x)
  | succ k ih =>
    rw [show t + (k + 1) = t + 1 + k by omega,
      ← Kernel.integral_traj_partialTraj (Nat.le_succ t) (integrable_rewardAt M ρ (by omega) x)]
    simp_rw [ih]
    rw [← Kernel.traj_map_frestrictLe t (t + 1), Kernel.map_apply _ (measurable_frestrictLe _),
      stationaryReward_succ]
    have hmap := integral_map (μ := Kernel.traj (M.stepKernel ρ) t x)
      (measurable_frestrictLe (t + 1)).aemeasurable
      (f := fun y => stationaryReward M σ k (RunPoint.lastState (t + 1) y))
      ((measurable_of_countable _).comp (RunPoint.measurable_lastState _)).aestronglyMeasurable
    exact hmap.trans ((integral_comp_eval_succ M ρ t x
      (f := fun z : RunPoint S A (t + 1) => stationaryReward M σ k z.2.2)
      ((measurable_of_countable _).comp (measurable_snd.comp measurable_snd))).trans
      (integral_state_stepKernel_of_dirac hρ t x _))

/-- **Value of continuing an algorithm that plays a stationary policy.** Let $M$ be a finite Markov
decision process with reward distributions $\mathcal R(s, a)$, mean rewards $R(s, a)$ and
transition probabilities $T(s' \mid s, a)$, on a finite set of states $S$ and a countable set of
actions $A$ whose σ-algebras make singletons measurable, let $0 \le \gamma < 1$ and let
$\sigma : S \to A$ be a deterministic stationary policy. Suppose that a learning algorithm, after
every history $h_t = (s_0, a_0, r_0, \dots, s_t)$, takes the action $\sigma(s_t)$ with probability
$1$. Then the value of continuing it after any history $h_t$ is $V^\sigma(s_t)$, where
$V^\sigma$ is the value of $\sigma$ in the Markov decision process with the mean rewards: the
unique function on $S$ with
$V^\sigma(s) = R(s, \sigma(s)) + \gamma \sum_{s'} T(s' \mid s, \sigma(s)) \, V^\sigma(s')$ for
every state $s$.

Source: derived here. -/
theorem continuationValue_eq_policyValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x)))
    (t : ℕ) (x : Π i : Iic t, RunPoint S A i) :
    M.continuationValue γ ρ t x =
      policyValue M.toMDP γ M.stochastic hγ0 hγ1 σ (RunPoint.lastState t x) := by
  rw [← tsum_stationaryReward_eq_policyValue M σ hγ0 hγ1, continuationValue,
    integral_tsum (fun k => ((RunPoint.measurable_rewardAt _).const_mul _).aestronglyMeasurable)]
  · simp_rw [integral_const_mul, integral_rewardAt_of_dirac hρ]
  · have hlt : ‖γ‖ₑ < 1 := by
      rw [Real.eNorm_eq_ofReal hγ0]
      exact ENNReal.ofReal_lt_one.2 hγ1
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ‖γ‖ₑ ^ k) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hlt).ne'
    refine tsum_le_tsum fun k => ?_
    calc ∫⁻ ω, ‖γ ^ k * RunPoint.rewardAt (t + k) ω‖ₑ ∂Kernel.traj (M.stepKernel ρ) t x
        ≤ ∫⁻ _, ‖γ‖ₑ ^ k ∂Kernel.traj (M.stepKernel ρ) t x := by
          refine lintegral_mono_ae ((ae_rewardAt_mem_Icc M ρ (Nat.le_add_right t k) x).mono
            fun ω hω => ?_)
          rw [eNorm_mul, eNorm_pow]
          calc ‖γ‖ₑ ^ k * ‖RunPoint.rewardAt (t + k) ω‖ₑ ≤ ‖γ‖ₑ ^ k * 1 := by
                gcongr
                rw [Real.eNorm_eq_ofReal hω.1]
                exact ENNReal.ofReal_le_one.2 hω.2
            _ = ‖γ‖ₑ ^ k := mul_one _
      _ = ‖γ‖ₑ ^ k := by simp

end Stationary

/-! ## The count -/

section Count

variable {S A : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **The sample complexity of exploration is a random variable.** Let $M$ be a finite Markov
decision process with reward distributions, on a finite set of states and a finite nonempty set of
actions whose σ-algebras make singletons measurable, let $0 \le \gamma < 1$, let $\mathcal A$ be a
learning algorithm, viewed as a non-stationary randomized policy, and let $\varepsilon$ be a real
number. The sample complexity of exploration of $\mathcal A$, as a function from runs to
$\{0, 1, 2, \dots\} \cup \{\infty\}$, is measurable for the product σ-algebra on runs and the
σ-algebra of all subsets of $\{0, 1, 2, \dots\} \cup \{\infty\}$.

Source: the ATLAS roadmap page *Sample complexity of exploration*, which calls the sample
complexity of exploration a random quantity; the proof is derived here. -/
theorem measurable_sampleComplexity (M : RewardMDP S A) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : RewardHistoryPolicy S A) (ε : ℝ) : Measurable (M.sampleComplexity γ hγ0 hγ1 ρ ε) := by
  have hcount (t : ℕ) : Measurable fun ω : Π n, RunPoint S A n =>
      M.continuationValue γ ρ t (frestrictLe t ω) <
        optimalValue M.toMDP γ M.stochastic hγ0 hγ1 (RunPoint.state t (ω t)) - ε :=
    measurableSet_setOfPred.1 (measurableSet_lt
      ((measurable_continuationValue M ρ γ t).comp (measurable_frestrictLe t))
      (((measurable_of_countable _).comp
        ((RunPoint.measurable_state t).comp (measurable_pi_apply t))).sub_const ε))
  exact measurable_encard.comp (measurable_setOfPred.comp (measurable_pi_iff.2 hcount))

/-- **An almost surely finite sample complexity is bounded with high probability.** Let $M$ be a
finite Markov decision process with reward distributions, on a finite set of states and a finite
nonempty set of actions whose σ-algebras make singletons measurable, let $0 \le \gamma < 1$, let
$\mathcal A$ be a learning algorithm, viewed as a non-stationary randomized policy, let
$\varepsilon$ be a real number and let $s_0$ be a state. If the sample complexity of exploration
of $\mathcal A$ is finite almost surely on the run of $\mathcal A$ in $M$ from $s_0$, then for
every $\delta > 0$ there is a natural number $C$ such that, with probability at least
$1 - \delta$, the sample complexity is at most $C$.

Source: the ATLAS roadmap page *Sample complexity of exploration*, in its remark that the
source's definition, read with the polynomial chosen for one fixed Markov decision process, would
be vacuous; the proof is derived here. -/
theorem exists_one_sub_le_measureReal_sampleComplexity_le (M : RewardMDP S A) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : RewardHistoryPolicy S A) (ε : ℝ) (s₀ : S)
    (hfin : ∀ᵐ ω ∂M.runMeasure ρ s₀, M.sampleComplexity γ hγ0 hγ1 ρ ε ω ≠ ⊤) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℕ, 1 - δ ≤ (M.runMeasure ρ s₀).real {ω | M.sampleComplexity γ hγ0 hγ1 ρ ε ω ≤ C} := by
  set μ := M.runMeasure ρ s₀
  set f := M.sampleComplexity γ hγ0 hγ1 ρ ε
  have hmono : Monotone fun C : ℕ => {ω | f ω ≤ C} := fun a b hab ω (hω : f ω ≤ a) =>
    hω.trans (by exact_mod_cast hab)
  have hU : μ (⋃ C : ℕ, {ω | f ω ≤ C}) = 1 := by
    have hset : ⋃ C : ℕ, {ω | f ω ≤ C} = {ω | f ω ≠ ⊤} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨C, hC⟩ => ne_top_of_le_ne_top (ENat.natCast_ne_top C) hC,
        fun h => ⟨(f ω).toNat, (ENat.natCast_toNat h).ge⟩⟩
    have hs : MeasurableSet {ω | f ω ≠ ⊤} :=
      (M.measurable_sampleComplexity γ hγ0 hγ1 ρ ε) (measurableSet_singleton ⊤).compl
    rw [hset]
    exact (prob_compl_eq_zero_iff hs).1 (ae_iff.1 hfin)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hlim
  have hlt : ENNReal.ofReal (1 - δ) < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
  obtain ⟨C, hC⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
  refine ⟨C, ?_⟩
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hC.le

/-- **An algorithm that plays an optimal stationary policy has sample complexity zero.** Let $M$
be a finite Markov decision process with reward distributions, on a finite set of states $S$ and a
finite nonempty set of actions $A$ whose σ-algebras make singletons measurable, let
$0 \le \gamma < 1$, and let $\sigma : S \to A$ be a deterministic stationary policy whose value
$V^\sigma$ in the Markov decision process with the mean rewards is the optimal value $V^*$.
Suppose that a learning algorithm, after every history $h_t = (s_0, a_0, r_0, \dots, s_t)$, takes
the action $\sigma(s_t)$ with probability $1$. Then for every $\varepsilon \ge 0$ its sample
complexity of exploration is $0$ on every run.

Source: derived here. -/
theorem sampleComplexity_eq_zero_of_policyValue_eq {M : RewardMDP S A}
    {ρ : RewardHistoryPolicy S A} {σ : S → A} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hσ : policyValue M.toMDP γ M.stochastic hγ0 hγ1 σ =
      optimalValue M.toMDP γ M.stochastic hγ0 hγ1)
    (hρ : ∀ t x, ρ.actionKernel t x = Measure.dirac (σ (RunPoint.lastState t x))) {ε : ℝ}
    (hε : 0 ≤ ε) (ω : Π n, RunPoint S A n) : M.sampleComplexity γ hγ0 hγ1 ρ ε ω = 0 := by
  rw [sampleComplexity, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro t ht
  rw [Set.mem_ofPred_eq, continuationValue_eq_policyValue hγ0 hγ1 hρ, hσ] at ht
  exact (sub_le_self _ hε).not_gt ht

end Count

end RewardMDP

/-! ## A sample complexity that is infinite -/

section Infinite

-- One state and two actions: action `true` pays `1` and action `false` pays `0`, both surely.
private noncomputable def twoArmMDP : RewardMDP Unit Bool where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩
  rewardLaw _ a := Measure.dirac (if a then 1 else 0)
  isProbabilityMeasure_rewardLaw _ _ := inferInstance
  ae_mem_Icc_rewardLaw _ a := by
    rw [ae_dirac_iff (p := fun r => r ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    cases a <;> simp
  integral_rewardLaw _ _ := integral_dirac _ _

/-- **The sample complexity of exploration can be infinite.** There are a Markov decision process
with reward distributions on one state and the two actions $\mathrm{true}$ and $\mathrm{false}$,
whose transition probabilities are all $1$ and whose reward distribution is the point mass at $1$
for $\mathrm{true}$ and at $0$ for $\mathrm{false}$, and a learning algorithm that takes
$\mathrm{false}$ with probability $1$ after every history, such that, with discount $\gamma = 1/2$
and $\varepsilon = 1$, the sample complexity of exploration of the algorithm is $\infty$ on every
run.

Source: the ATLAS roadmap page *Sample complexity of exploration*, which says that the sample
complexity of exploration may be infinite; the example and its proof are derived here. -/
theorem exists_sampleComplexity_eq_top :
    ∃ (M : RewardMDP Unit Bool) (ρ : RewardHistoryPolicy Unit Bool),
      (∀ s a, M.rewardLaw s a = Measure.dirac (if a then 1 else 0)) ∧
      (∀ s a s', M.prob s a s' = 1) ∧ (∀ t x, ρ.actionKernel t x = Measure.dirac false) ∧
      ∀ (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1) (ω : Π n, RunPoint Unit Bool n),
        M.sampleComplexity (1 / 2) hγ0 hγ1 ρ 1 ω = ⊤ := by
  -- The algorithm takes `false` after every history.
  refine ⟨twoArmMDP, ⟨fun _ => Kernel.deterministic (fun _ => false) measurable_const,
    fun _ => inferInstance⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun hγ0 hγ1 ω => ?_⟩
  have hfalse : policyValue twoArmMDP.toMDP (1 / 2) twoArmMDP.stochastic hγ0 hγ1
      (fun _ => false) = fun _ => 0 := by
    refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ (funext fun s => ?_)).symm
    simp [policyBellman, qValue, twoArmMDP]
  have htrue : policyValue twoArmMDP.toMDP (1 / 2) twoArmMDP.stochastic hγ0 hγ1
      (fun _ => true) = fun _ => 2 := by
    refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ (funext fun s => ?_)).symm
    simp only [policyBellman, qValue, twoArmMDP, ↓reduceIte, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num
  have hopt (s : Unit) :
      (2 : ℝ) ≤ optimalValue twoArmMDP.toMDP (1 / 2) twoArmMDP.stochastic hγ0 hγ1 s := by
    have h := policyValue_le_optimalValue twoArmMDP.stochastic hγ0 hγ1 (fun _ => true) s
    rwa [htrue] at h
  rw [RewardMDP.sampleComplexity, Set.encard_eq_top_iff]
  refine Set.infinite_univ.mono fun t _ => ?_
  rw [Set.mem_ofPred_eq, RewardMDP.continuationValue_eq_policyValue (σ := fun _ => false) hγ0 hγ1
    (fun _ _ => rfl), hfalse]
  linarith [hopt (RunPoint.state t (ω t))]

end Infinite

end Cslib.Algorithms.Lean.MarkovDecision
