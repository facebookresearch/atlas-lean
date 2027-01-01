/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contracting for experimentation with hidden ability and hidden effort

The model of [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
pp. 1044–1046)][halac2016optimal]. A principal employs an agent on a project that is good with
common prior probability `β₀`. The agent privately knows his ability `θ ∈ {L, H}`, which the
principal believes to be high with probability `μ₀`. In each period the agent works, at cost `c`, or
shirks; the principal does not observe this choice. A period of work on a good project succeeds with
probability `λ_θ`; success is public, worth `1` to the principal, and ends the need for effort. Both
parties are risk neutral and discount the future with the common factor `δ`.

At date zero the principal offers a menu of contracts `C = (T, W₀, b, l)`, each with a recommended
effort plan; the agent picks a contract and then works or shirks in each period until success or
the termination date `T`. In the payoffs of any plan, a deviation from the recommended plan
included, the terms of each period are weighted, in each state of the project, by that plan's own
probability of no success before the period.

The definitions take the five parameters as arbitrary real numbers, and `Environment.IsAdmissible`
records the ranges `0 < β₀ < 1`, `0 < μ₀ < 1`, `0 < λ_L < λ_H < 1`, `c > 0` and `0 < δ ≤ 1`. When
`0 ≤ β₀ ≤ 1` and `0 ≤ λ_θ ≤ 1`, the payoff formulas are expected discounted payoffs, and when
moreover `β₀ < 1`, the beliefs are conditional probabilities that the project is good.

## Main definitions

* `Ability`, `Environment`, `Environment.IsAdmissible`, `Environment.ExperimentationIsEfficient`:
  the abilities, the parameters, their ranges and the efficiency of experimentation for both
  abilities.
* `Contract`, `EffortPlan`, `EffortPlan.workCount`: contracts, effort plans and the number of
  periods in which a plan works.
* `agentPayoff`, `principalPayoff`, `IsOptimalPlan`, `surplus`: the two parties' payoffs, the
  agent's optimal plans and the surplus of a plan.
* `belief`, `firstBestStop`, `firstBestSurplus`: the beliefs after uninterrupted work, the
  first-best stopping times and the first-best surplus.
* `Menu`, its constraints `Menu.IsEffortIncentiveCompatible`, `Menu.IsIndividuallyRational`,
  `Menu.IsSelfSelecting` and `Menu.IsSelfSelectingWithContractibleEffort`, the three programs
  `Menu.IsFeasible`, `Menu.IsFeasibleWithContractibleEffort` and `Menu.IsFeasibleWithKnownAbility`,
  `Menu.principalValue`, `IsOptimalFor`, `IsOptimalMenu`, `Menu.ImplementsFirstBest` and
  `Menu.ExtractsAllSurplus`.

## Implementation notes

A contract with termination date `T` stores its bonuses and penalties, and an effort plan its
choices, as functions on `Fin T`: the index `i` stands for the period `i + 1`, which is discounted
by `δ ^ (i + 1)`, and an effort plan works in that period when its value at `i` is `true`.

A statement after [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation*
(Theorems 1 and 2, pp. 1049–1050)][halac2016optimal], with the clause on the high type under the
existence of an optimal menu, is the one wanted declaration in
`WantedExt.Economics.ContractingForExperimentationWanted`. The theorems below prove:

* `belief_zero`, `belief_one`: `β̄_0 = β̄_1 = β₀`; `belief_succ`: for `0 ≤ β₀ < 1`, `λ_θ ≤ 1` and
  `t ≥ 1`, `β̄_{t+1} = β̄_t (1 - λ_θ) / (β̄_t (1 - λ_θ) + (1 - β̄_t))`; `belief_antitone`: for
  `0 ≤ β₀ < 1` and `0 ≤ λ_θ ≤ 1`, the beliefs decrease in `t`;
* `mem_iff_le_firstBestStop`, `firstBestStop_isGreatest`, `one_le_firstBestStop`: for
  `0 ≤ β₀ < 1`, `0 < λ_θ < 1`, `c > 0` and `c ≤ β₀ λ_θ`, `t̄_θ` is the largest `t` with
  `β̄_t λ_θ ≥ c`, and it is at least `1`; `succ_mem_iff_lt_firstBestStop`: under the first three
  of these conditions alone, `c ≤ β̄_{n+1} λ_θ` holds exactly when `n < t̄_θ`;
* `agentPayoff_add_principalPayoff`: for all real parameters, the two payoffs add up to the
  surplus;
* `surplus_le_firstBestSurplus`: for `0 ≤ β₀ < 1`, `0 < λ_θ < 1`, `c > 0` and `0 ≤ δ ≤ 1`, no
  contract length and no effort plan has a surplus above `S̄_θ`, which a plan working in each of the
  first `t̄_θ` periods attains, for all real parameters (`surplus_allWork_firstBestStop`,
  `surplus_eq_firstBestSurplus`);
* `principalValue_le_of_isIndividuallyRational`: under these conditions for both abilities and
  `0 ≤ μ₀ ≤ 1`, a menu satisfying the participation constraints has a value of at most
  `μ₀ S̄_H + (1 - μ₀) S̄_L`, which a menu attains when it implements the first best and leaves both
  abilities a payoff of zero (`Menu.principalValue_eq_of_implementsFirstBest`);
* `firstBest_of_contractibleEffort` and `firstBest_of_knownAbility`: the theorem of [M. Halac,
  N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Theorem 1,
  p. 1049)][halac2016optimal], the first part of the wanted statement, for every admissible
  environment in which experimentation is efficient; the theorems keep that hypothesis, the
  source's Assumption 1, although their conclusions hold without it.

## References

* [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
  pp. 1044–1046, the environment, contracts and payoffs (2.1) and (2.2); Section 3, pp. 1047–1049,
  the first best, (3.1), (3.2) and Assumption 1, the two benchmarks and Theorem 1; Section 4,
  pp. 1049–1050, the principal's program and Theorem 2)][halac2016optimal]. -/

@[expose] public section

namespace Domains.Economics.ContractingForExperimentation

open Finset

/-! ### The environment -/

/-- **Abilities in contracting for experimentation.** The agent's ability $\theta$ is low,
$\theta = L$, or high, $\theta = H$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
p. 1044)][halac2016optimal]. -/
inductive Ability
  /-- The low ability $L$. -/
  | low
  /-- The high ability $H$. -/
  | high

/-- **Experimentation environments.** An experimentation environment consists of five parameters:
the common prior $\beta_0$ that the project is good, the principal's prior $\mu_0$ that the agent's
ability is high, for each ability $\theta \in \{L, H\}$ the probability $\lambda_\theta$ that a
period of work on a good project succeeds, the cost $c$ of a period of work, and the common
discount factor $\delta$. No condition on these real numbers is part of the definition.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
pp. 1044–1045)][halac2016optimal]. -/
structure Environment where
  /-- The common prior $\beta_0$ that the project is good. -/
  goodPrior : ℝ
  /-- The principal's prior $\mu_0$ that the agent's ability is high. -/
  highPrior : ℝ
  /-- The probability $\lambda_\theta$ that a period of work on a good project succeeds. -/
  successProb : Ability → ℝ
  /-- The cost $c$ of a period of work. -/
  cost : ℝ
  /-- The common discount factor $\delta$. -/
  discount : ℝ

namespace Environment

/-- **Admissible experimentation environments.** An experimentation environment with priors
$\beta_0$ and $\mu_0$, success probabilities $\lambda_L$ and $\lambda_H$, cost $c$ and discount
factor $\delta$ is admissible if $0 < \beta_0 < 1$, $0 < \mu_0 < 1$,
$0 < \lambda_L < \lambda_H < 1$, $c > 0$ and $0 < \delta \le 1$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
pp. 1044–1045)][halac2016optimal]. -/
structure IsAdmissible (E : Environment) : Prop where
  /-- The prior $\beta_0$ that the project is good is positive. -/
  goodPrior_pos : 0 < E.goodPrior
  /-- The prior $\beta_0$ that the project is good is less than $1$. -/
  goodPrior_lt_one : E.goodPrior < 1
  /-- The prior $\mu_0$ that the agent's ability is high is positive. -/
  highPrior_pos : 0 < E.highPrior
  /-- The prior $\mu_0$ that the agent's ability is high is less than $1$. -/
  highPrior_lt_one : E.highPrior < 1
  /-- The low ability's success probability $\lambda_L$ is positive. -/
  successProb_low_pos : 0 < E.successProb .low
  /-- The low ability's success probability is below the high ability's: $\lambda_L < \lambda_H$. -/
  successProb_low_lt_high : E.successProb .low < E.successProb .high
  /-- The high ability's success probability $\lambda_H$ is less than $1$. -/
  successProb_high_lt_one : E.successProb .high < 1
  /-- The cost $c$ of a period of work is positive. -/
  cost_pos : 0 < E.cost
  /-- The discount factor $\delta$ is positive. -/
  discount_pos : 0 < E.discount
  /-- The discount factor $\delta$ is at most $1$. -/
  discount_le_one : E.discount ≤ 1

/-- **Efficient experimentation.** In an experimentation environment with prior $\beta_0$ that the
project is good, success probabilities $\lambda_L$ and $\lambda_H$ and cost $c$ of a period of
work, experimentation is efficient for both abilities if $\beta_0 \lambda_\theta > c$ for
$\theta \in \{L, H\}$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Assumption 1,
p. 1047)][halac2016optimal]. -/
def ExperimentationIsEfficient (E : Environment) : Prop :=
  ∀ θ, E.cost < E.goodPrior * E.successProb θ

end Environment

/-! ### Contracts, effort plans and payoffs -/

/-- **Contracts for experimentation.** A contract $C = (T, W_0, b, l)$ consists of a termination
date $T \in \{0, 1, 2, \dots\}$, an up-front transfer $W_0 \in \mathbb{R}$ made at date zero, and,
for each period $t \in \{1, \dots, T\}$, a bonus $b_t \in \mathbb{R}$, transferred in period $t$ if
the project succeeds in period $t$, and a penalty $l_t \in \mathbb{R}$, transferred in period $t$ if
the project has succeeded neither in period $t$ nor before. Each transfer is paid by the principal
to the agent and may have either sign.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
p. 1045)][halac2016optimal]. The source also assumes, without loss of generality, that a contract
with $T > 0$ has $b_T \ne 0$ or $l_T \ne 0$ (Section 2, p. 1045). -/
structure Contract where
  /-- The termination date $T$. -/
  termination : ℕ
  /-- The up-front transfer $W_0$. -/
  upfront : ℝ
  /-- The bonus $b_{i + 1}$ of the period $i + 1$. -/
  bonus : Fin termination → ℝ
  /-- The penalty $l_{i + 1}$ of the period $i + 1$. -/
  penalty : Fin termination → ℝ

/-- **Effort plans for experimentation contracts.** An effort plan for a contract with termination
date $T$ is a vector $a = (a_1, \dots, a_T) \in \{0, 1\}^T$: $a_t = 1$ stands for work in period
$t$, as long as the project has not succeeded before, and $a_t = 0$ for shirking in period $t$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
p. 1045)][halac2016optimal]. -/
abbrev EffortPlan (T : ℕ) : Type := Fin T → Bool

/-- **Number of working periods.** For an effort plan $a = (a_1, \dots, a_T) \in \{0, 1\}^T$, the
number $\#\{t \in \{1, \dots, T\} : a_t = 1\}$ of periods in which $a$ prescribes work.

Source: introduced here, for the numbers $t_L$ and $t_H$ of periods of work in an optimal menu in
[M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Theorem 2,
p. 1050)][halac2016optimal]. Footnote 25, on the proof of Theorem 2, notes that this proof does not
show the low type's periods of work to form a consecutive run starting with period $1$ (p. 1050). -/
def EffortPlan.workCount {T : ℕ} (a : EffortPlan T) : ℕ :=
  #{i | a i = true}

/-- **The agent's payoff in contracting for experimentation.** In an experimentation environment
with prior $\beta_0$ that the project is good, success probabilities $\lambda_\theta$, cost $c$ of a
period of work and discount factor $\delta$, the payoff at date zero of an agent of ability $\theta$
who accepts a contract $C = (T, W_0, b, l)$ and follows an effort plan $a \in \{0, 1\}^T$ is
defined, for all real values of these parameters, as

$$
U^\theta_0(C, a) = W_0 + (1 - \beta_0) \sum_{t=1}^T \delta^t (l_t - a_t c)
  + \beta_0 \sum_{t=1}^T \delta^t \Big[\prod_{s=1}^{t-1} (1 - a_s \lambda_\theta)\Big]
  \big[a_t (\lambda_\theta b_t - c) + (1 - a_t \lambda_\theta) l_t\big].
$$

When $0 \le \beta_0 \le 1$ and $0 \le \lambda_\theta \le 1$, $U^\theta_0(C, a)$ is the agent's
expected payoff at date zero, with period $t$ discounted by $\delta^t$, and
$\prod_{s=1}^{t-1} (1 - a_s \lambda_\theta)$ is the probability, given a good project, that the
plan $a$ yields no success before period $t$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2, (2.2),
p. 1046)][halac2016optimal]. -/
noncomputable def agentPayoff (E : Environment) (θ : Ability) (C : Contract)
    (a : EffortPlan C.termination) : ℝ :=
  C.upfront
    + (1 - E.goodPrior) * ∑ i, E.discount ^ (i.val + 1) * (C.penalty i - (a i).toNat * E.cost)
    + E.goodPrior * ∑ i, E.discount ^ (i.val + 1) *
      (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
      ((a i).toNat * (E.successProb θ * C.bonus i - E.cost)
        + (1 - (a i).toNat * E.successProb θ) * C.penalty i)

/-- **The principal's payoff in contracting for experimentation.** In an experimentation
environment with prior $\beta_0$ that the project is good, success probabilities $\lambda_\theta$
and discount factor $\delta$, the payoff at date zero of the principal from an agent of ability
$\theta$ who accepts a contract $C = (T, W_0, b, l)$ and follows an effort plan
$a \in \{0, 1\}^T$, when a success is worth $1$ to the principal, is defined, for all real values
of these parameters, as

$$
\Pi^\theta_0(C, a) = -W_0 - (1 - \beta_0) \sum_{t=1}^T \delta^t l_t
  + \beta_0 \sum_{t=1}^T \delta^t \Big[\prod_{s=1}^{t-1} (1 - a_s \lambda_\theta)\Big]
  \big[a_t \lambda_\theta (1 - b_t) - (1 - a_t \lambda_\theta) l_t\big].
$$

When $0 \le \beta_0 \le 1$ and $0 \le \lambda_\theta \le 1$, $\Pi^\theta_0(C, a)$ is the
principal's expected payoff at date zero, with period $t$ discounted by $\delta^t$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2, (2.1),
p. 1045)][halac2016optimal]. -/
noncomputable def principalPayoff (E : Environment) (θ : Ability) (C : Contract)
    (a : EffortPlan C.termination) : ℝ :=
  -C.upfront - (1 - E.goodPrior) * ∑ i, E.discount ^ (i.val + 1) * C.penalty i
    + E.goodPrior * ∑ i, E.discount ^ (i.val + 1) *
      (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
      ((a i).toNat * E.successProb θ * (1 - C.bonus i)
        - (1 - (a i).toNat * E.successProb θ) * C.penalty i)

/-- **Optimal effort plans.** In an experimentation environment, an effort plan
$a \in \{0, 1\}^T$ is optimal for an agent of ability $\theta$ under a contract $C$ with
termination date $T$, written $a \in \alpha^\theta(C)$, if $U^\theta_0(C, a') \le U^\theta_0(C, a)$
for every effort plan $a' \in \{0, 1\}^T$. Here $U^\theta_0$ is the agent's payoff at date zero,
an expected discounted payoff when the success probability $\lambda_\theta$ and the prior $\beta_0$
that the project is good lie in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
p. 1049)][halac2016optimal]. -/
def IsOptimalPlan (E : Environment) (θ : Ability) (C : Contract) (a : EffortPlan C.termination) :
    Prop :=
  ∀ a' : EffortPlan C.termination, agentPayoff E θ C a' ≤ agentPayoff E θ C a

/-- **The surplus of an effort plan.** In an experimentation environment with prior $\beta_0$ that
the project is good, success probabilities $\lambda_\theta$, cost $c$ of a period of work and
discount factor $\delta$, the surplus of an effort plan $a \in \{0, 1\}^T$ followed by an agent of
ability $\theta$ is defined, for all real values of these parameters, as

$$
S^\theta(a) = \sum_{t=1}^T \delta^t a_t \Big[\beta_0 \Big(\prod_{s=1}^{t-1}
  (1 - a_s \lambda_\theta)\Big) (\lambda_\theta - c) - (1 - \beta_0) c\Big].
$$

When $0 \le \beta_0 \le 1$ and $0 \le \lambda_\theta \le 1$, $S^\theta(a)$ is the expected value
at date zero of a success, worth $1$, less the expected cost of effort, with period $t$ discounted
by $\delta^t$.

Source: introduced here, for the first-best surplus of [M. Halac, N. Kartik and Q. Liu, *Optimal
Contracts for Experimentation* (Section 3.1, p. 1048)][halac2016optimal]. The source gives it for
the plan that works in each of the periods $1, \dots, \bar t_\theta$, where $\bar t_\theta$ is the
first-best stopping time of $\theta$ (p. 1048). -/
noncomputable def surplus (E : Environment) (θ : Ability) {T : ℕ} (a : EffortPlan T) : ℝ :=
  ∑ i, E.discount ^ (i.val + 1) * (a i).toNat *
    (E.goodPrior * (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
      (E.successProb θ - E.cost) - (1 - E.goodPrior) * E.cost)

/-! ### Beliefs and the first best -/

/-- **Beliefs after uninterrupted work.** In an experimentation environment with success
probabilities $\lambda_\theta$ and prior $\beta_0$ that the project is good, the belief
$\bar\beta^\theta_t$ of ability $\theta$ after uninterrupted work, for $t \in \{0, 1, 2, \dots\}$,
is defined, for all real values of these parameters, by $\bar\beta^\theta_0 = \beta_0$ and, for
$t \ge 1$,

$$
\bar\beta^\theta_t = \frac{\beta_0 (1 - \lambda_\theta)^{t - 1}}
  {\beta_0 (1 - \lambda_\theta)^{t - 1} + (1 - \beta_0)}.
$$

A quotient with denominator $0$ is read as $0$, and the formula with $t - 1$ read as $0$ also gives
$\bar\beta^\theta_0$. When $0 \le \beta_0 < 1$ and $0 \le \lambda_\theta \le 1$,
$\bar\beta^\theta_t$ is the conditional probability that the project is good given that an agent
of ability $\theta$ has worked without success in each of the periods $1, \dots, t - 1$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 3.1,
(3.2), p. 1047)][halac2016optimal]. -/
noncomputable def belief (E : Environment) (θ : Ability) (t : ℕ) : ℝ :=
  E.goodPrior * (1 - E.successProb θ) ^ (t - 1) /
    (E.goodPrior * (1 - E.successProb θ) ^ (t - 1) + (1 - E.goodPrior))

/-- **First-best stopping times.** In an experimentation environment with prior $\beta_0$ that the
project is good, success probabilities $\lambda_\theta$ and cost $c$ of a period of work, the
first-best stopping time of ability $\theta$ is

$$
\bar t_\theta = \max\{t \ge 0 : \bar\beta^\theta_t \lambda_\theta \ge c\},
$$

where $\bar\beta^\theta_0 = \beta_0$ and, for $t \ge 1$,
$\bar\beta^\theta_t = \beta_0 (1 - \lambda_\theta)^{t-1} / \bigl(\beta_0
(1 - \lambda_\theta)^{t-1} + 1 - \beta_0\bigr)$, a quotient with denominator $0$ being read as
$0$. When no $t \ge 0$ satisfies $\bar\beta^\theta_t \lambda_\theta \ge c$, or infinitely many do,
$\bar t_\theta = 0$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 3.1,
(3.1), p. 1047)][halac2016optimal]. The source notes that (3.1) is well defined only when
$c \le \beta_0 \lambda_\theta$, and that when $c > \beta_0 \lambda_\theta$ the efficient choice is
not to experiment, $\bar t_\theta = 0$ (p. 1047). -/
noncomputable def firstBestStop (E : Environment) (θ : Ability) : ℕ :=
  sSup {t : ℕ | E.cost ≤ belief E θ t * E.successProb θ}

/-- **First-best surplus.** In an experimentation environment with prior $\beta_0$ that the project
is good, success probabilities $\lambda_\theta$, cost $c$ of a period of work and discount factor
$\delta$, the first-best surplus of ability $\theta$ is defined, for all real values of these
parameters, as

$$
\bar S_\theta = \sum_{t=1}^{\bar t_\theta} \delta^t \big[\beta_0 (1 - \lambda_\theta)^{t - 1}
  (\lambda_\theta - c) - (1 - \beta_0) c\big],
$$

where $\bar t_\theta$ is the first-best stopping time of $\theta$. When $0 \le \beta_0 \le 1$ and
$0 \le \lambda_\theta \le 1$, $\bar S_\theta$ is the expected discounted surplus at date zero when
an agent of ability $\theta$ works in each of the periods $1, \dots, \bar t_\theta$ until the
project succeeds.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 3.1,
p. 1048)][halac2016optimal]. -/
noncomputable def firstBestSurplus (E : Environment) (θ : Ability) : ℝ :=
  ∑ t ∈ range (firstBestStop E θ), E.discount ^ (t + 1) *
    (E.goodPrior * (1 - E.successProb θ) ^ t * (E.successProb θ - E.cost)
      - (1 - E.goodPrior) * E.cost)

/-! ### Menus and the principal's programs -/

/-- **Menus of contracts with recommended effort plans.** A menu assigns to each ability
$\theta \in \{L, H\}$ a contract $C^\theta$ and a recommended effort plan
$a^\theta \in \{0, 1\}^{T^\theta}$, where $T^\theta$ is the termination date of $C^\theta$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
p. 1049)][halac2016optimal]. -/
structure Menu where
  /-- The contract $C^\theta$ intended for each ability $\theta$. -/
  contract : Ability → Contract
  /-- The effort plan $a^\theta$ recommended to each ability $\theta$. -/
  plan : (θ : Ability) → EffortPlan (contract θ).termination

namespace Menu

/-- **The principal's value of a menu.** In an experimentation environment with prior $\mu_0$ that
the agent's ability is high, success probabilities $\lambda_\theta$ and prior $\beta_0$ that the
project is good, the principal's value of a menu that assigns to each ability $\theta$ a contract
$C^\theta$ and a recommended effort plan $a^\theta$ is
$\mu_0 \Pi^H_0(C^H, a^H) + (1 - \mu_0) \Pi^L_0(C^L, a^L)$, where $\Pi^\theta_0(C, a)$ is the
principal's payoff at date zero from an agent of ability $\theta$ who accepts the contract $C$ and
follows the effort plan $a$. When $0 \le \mu_0 \le 1$, $0 \le \beta_0 \le 1$ and
$0 \le \lambda_\theta \le 1$ for both abilities, this value is the expected discounted payoff of
the principal at date zero when each ability $\theta$ takes $C^\theta$ and follows $a^\theta$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
p. 1049)][halac2016optimal]. -/
noncomputable def principalValue (E : Environment) (m : Menu) : ℝ :=
  E.highPrior * principalPayoff E .high (m.contract .high) (m.plan .high)
    + (1 - E.highPrior) * principalPayoff E .low (m.contract .low) (m.plan .low)

/-- **Effort incentive compatibility.** In an experimentation environment, a menu that assigns to
each ability $\theta$ a contract $C^\theta$, with termination date $T^\theta$, and a recommended
effort plan $a^\theta \in \{0, 1\}^{T^\theta}$ is incentive compatible for effort if, for each
ability $\theta$, $a^\theta$ is optimal for $\theta$ under $C^\theta$:
$U^\theta_0(C^\theta, a) \le U^\theta_0(C^\theta, a^\theta)$ for every effort plan
$a \in \{0, 1\}^{T^\theta}$, plans that shirk in some periods included. Here $U^\theta_0$ is
the agent's payoff at date zero, an expected discounted payoff when the success probability
$\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
constraint (IC$^\theta_a$), p. 1049)][halac2016optimal]. -/
def IsEffortIncentiveCompatible (E : Environment) (m : Menu) : Prop :=
  ∀ θ, IsOptimalPlan E θ (m.contract θ) (m.plan θ)

/-- **Participation constraints for experimentation menus.** In an experimentation environment, a
menu that assigns to each ability $\theta$ a contract $C^\theta$ and a recommended effort plan
$a^\theta$ satisfies the participation constraints if $U^\theta_0(C^\theta, a^\theta) \ge 0$ for
each ability $\theta$. Here $U^\theta_0$ is the agent's payoff at date zero, an expected discounted
payoff when the success probability $\lambda_\theta$ and the prior $\beta_0$ that the project is
good lie in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
constraint (IR$^\theta$), p. 1049)][halac2016optimal]. -/
def IsIndividuallyRational (E : Environment) (m : Menu) : Prop :=
  ∀ θ, 0 ≤ agentPayoff E θ (m.contract θ) (m.plan θ)

/-- **Self-selection constraints for experimentation menus.** In an experimentation environment, a
menu that assigns to each ability $\theta$ a contract $C^\theta$ and a recommended effort plan
$a^\theta$ satisfies the self-selection constraints if, for all abilities $\theta$ and $\theta'$
and every effort plan $a$ of $C^{\theta'}$, $U^\theta_0(C^{\theta'}, a) \le U^\theta_0(C^\theta,
a^\theta)$: an agent of either ability does no better with any contract of the menu, followed by
any plan, than with his own contract and its recommended plan. Here $U^\theta_0$ is
the agent's payoff at date zero, an expected discounted payoff when the success probability
$\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
constraint (IC$^{\theta\theta'}$), p. 1049)][halac2016optimal]. -/
def IsSelfSelecting (E : Environment) (m : Menu) : Prop :=
  ∀ θ θ' (a : EffortPlan (m.contract θ').termination),
    agentPayoff E θ (m.contract θ') a ≤ agentPayoff E θ (m.contract θ) (m.plan θ)

/-- **Self-selection with contractible effort.** In an experimentation environment, a menu that
assigns to each ability $\theta$ a contract $C^\theta$ and a recommended effort plan $a^\theta$
satisfies the self-selection constraints with contractible effort if
$U^\theta_0(C^{\theta'}, a^{\theta'}) \le U^\theta_0(C^\theta, a^\theta)$ for all abilities
$\theta$ and $\theta'$. These are the self-selection constraints when effort is observable and
contractible: an agent who takes a contract of the menu follows its recommended plan. Here
$U^\theta_0$ is the agent's payoff at date zero, an expected discounted payoff when the success
probability $\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: introduced here, for the benchmark without moral hazard, in which effort is observable and
contractible, of [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation*
(Section 3.2, pp. 1048–1049)][halac2016optimal]. -/
def IsSelfSelectingWithContractibleEffort (E : Environment) (m : Menu) : Prop :=
  ∀ θ θ', agentPayoff E θ (m.contract θ') (m.plan θ') ≤ agentPayoff E θ (m.contract θ) (m.plan θ)

/-- **Feasible menus.** In an experimentation environment, with hidden ability and hidden effort,
a menu of contracts with recommended effort plans is feasible if it is incentive compatible for
effort, satisfies the participation constraints and satisfies the self-selection constraints:
for each ability $\theta$, with contract $C^\theta$ and recommended plan $a^\theta$, the plan
$a^\theta$ maximizes $U^\theta_0(C^\theta, \cdot)$ over all effort plans of $C^\theta$,
$U^\theta_0(C^\theta, a^\theta) \ge 0$, and $U^\theta_0(C^{\theta'}, a) \le
U^\theta_0(C^\theta, a^\theta)$ for every ability $\theta'$ and every effort plan $a$ of
$C^{\theta'}$. Here $U^\theta_0$ is the agent's payoff at date zero, an expected discounted payoff
when the success probability $\lambda_\theta$ and the prior $\beta_0$ that the project is good lie
in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4, the
principal's program, p. 1049)][halac2016optimal]. -/
def IsFeasible (E : Environment) (m : Menu) : Prop :=
  m.IsEffortIncentiveCompatible E ∧ m.IsIndividuallyRational E ∧ m.IsSelfSelecting E

/-- **Feasible menus without moral hazard.** In an experimentation environment in which effort is
observable and contractible, a menu of contracts with recommended effort plans is feasible if it
satisfies the participation constraints and the self-selection constraints with contractible
effort: for each ability $\theta$, with contract $C^\theta$ and recommended plan $a^\theta$,
$U^\theta_0(C^\theta, a^\theta) \ge 0$ and $U^\theta_0(C^{\theta'}, a^{\theta'}) \le
U^\theta_0(C^\theta, a^\theta)$ for every ability $\theta'$. No incentive constraint for effort
applies. Here $U^\theta_0$ is the agent's payoff at date zero, an expected discounted payoff when
the success probability $\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in
$[0, 1]$.

Source: introduced here, for the benchmark without moral hazard of [M. Halac, N. Kartik and Q. Liu,
*Optimal Contracts for Experimentation* (Section 3.2, pp. 1048–1049)][halac2016optimal]. -/
def IsFeasibleWithContractibleEffort (E : Environment) (m : Menu) : Prop :=
  m.IsIndividuallyRational E ∧ m.IsSelfSelectingWithContractibleEffort E

/-- **Feasible menus without adverse selection.** In an experimentation environment in which the
agent's ability is known to the principal, who offers the contract $C^\theta$ with recommended
effort plan $a^\theta$ to an agent of ability $\theta$, a menu is feasible if it is incentive
compatible for effort and satisfies the participation constraints: for each ability $\theta$, the
plan $a^\theta$ maximizes $U^\theta_0(C^\theta, \cdot)$ over all effort plans of $C^\theta$ and
$U^\theta_0(C^\theta, a^\theta) \ge 0$. No self-selection constraint applies. Here $U^\theta_0$ is
the agent's payoff at date zero, an expected discounted payoff when the success probability
$\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: introduced here, for the benchmark without adverse selection of [M. Halac, N. Kartik and
Q. Liu, *Optimal Contracts for Experimentation* (Section 3.2, p. 1048)][halac2016optimal]. -/
def IsFeasibleWithKnownAbility (E : Environment) (m : Menu) : Prop :=
  m.IsEffortIncentiveCompatible E ∧ m.IsIndividuallyRational E

/-- **Menus implementing the first best.** In an experimentation environment, a menu that assigns
to each ability $\theta$ a contract $C^\theta$ and a recommended effort plan $a^\theta$ implements
the first best if, for each ability $\theta$, the termination date of $C^\theta$ is the first-best
stopping time $\bar t_\theta$ of $\theta$ and $a^\theta$ prescribes work in each period
$1, \dots, \bar t_\theta$, as long as the project has not succeeded before.

Source: introduced here, for the implementation of the first best in [M. Halac, N. Kartik and
Q. Liu, *Optimal Contracts for Experimentation* (Section 3.2, pp. 1048–1049, and Theorem 1,
p. 1049)][halac2016optimal]. -/
def ImplementsFirstBest (E : Environment) (m : Menu) : Prop :=
  ∀ θ, (m.contract θ).termination = firstBestStop E θ ∧ ∀ i, m.plan θ i = true

/-- **Menus extracting all the surplus.** In an experimentation environment, a menu that assigns to
each ability $\theta$ a contract $C^\theta$ and a recommended effort plan $a^\theta$ extracts all
the surplus if $U^\theta_0(C^\theta, a^\theta) = 0$ for each ability $\theta$. Here $U^\theta_0$ is
the agent's payoff at date zero, an expected discounted payoff when the success probability
$\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: introduced here, for the extraction of all the surplus in [M. Halac, N. Kartik and Q. Liu,
*Optimal Contracts for Experimentation* (Section 3.2, pp. 1048–1049, and Theorem 1,
p. 1049)][halac2016optimal]. -/
def ExtractsAllSurplus (E : Environment) (m : Menu) : Prop :=
  ∀ θ, agentPayoff E θ (m.contract θ) (m.plan θ) = 0

end Menu

/-- **Optimal menus of a program.** In an experimentation environment with prior $\mu_0$ that the
agent's ability is high, a menu of contracts with recommended effort plans is optimal for a
feasibility condition $P$ on menus if it satisfies $P$ and no menu satisfying $P$ has a larger
value $\mu_0 \Pi^H_0(C^H, a^H) + (1 - \mu_0) \Pi^L_0(C^L, a^L)$ for the principal, where $C^\theta$
and $a^\theta$ are the contract and the recommended plan of ability $\theta$. Here $\Pi^\theta_0$ is
the principal's payoff at date zero, an expected discounted payoff when the success
probability $\lambda_\theta$ and the prior $\beta_0$ that the project is good lie in $[0, 1]$.

Source: introduced here, for the principal's programs of [M. Halac, N. Kartik and Q. Liu, *Optimal
Contracts for Experimentation* (Section 3.2, pp. 1048–1049, and Section 4,
p. 1049)][halac2016optimal]. -/
def IsOptimalFor (E : Environment) (P : Menu → Prop) (m : Menu) : Prop :=
  P m ∧ ∀ m', P m' → m'.principalValue E ≤ m.principalValue E

/-- **Optimal menus.** In an experimentation environment with prior $\mu_0$ that the agent's
ability is high, an optimal menu of contracts with recommended effort plans maximizes the
principal's value $\mu_0 \Pi^H_0(C^H, a^H) + (1 - \mu_0) \Pi^L_0(C^L, a^L)$ among the menus that
are incentive compatible for effort and satisfy the participation and self-selection constraints:
for each ability $\theta$, with contract $C^\theta$ and recommended plan $a^\theta$, the plan
$a^\theta$ maximizes $U^\theta_0(C^\theta, \cdot)$ over all effort plans of $C^\theta$,
$U^\theta_0(C^\theta, a^\theta) \ge 0$, and $U^\theta_0(C^{\theta'}, a) \le U^\theta_0(C^\theta,
a^\theta)$ for every ability $\theta'$ and every effort plan $a$ of $C^{\theta'}$. Here
$U^\theta_0$ and $\Pi^\theta_0$ are the agent's and the principal's payoffs at date zero, which
are expected discounted payoffs when the success probability $\lambda_\theta$ and the prior
$\beta_0$ that the project is good lie in $[0, 1]$.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 4,
p. 1049)][halac2016optimal]. -/
def IsOptimalMenu (E : Environment) (m : Menu) : Prop :=
  IsOptimalFor E (Menu.IsFeasible E) m

/-! ### Beliefs and first-best stopping times -/

variable {E : Environment} {θ : Ability}

/-- **Belief at period zero.** The belief at the beginning of period `0` is the prior. -/
theorem belief_zero : belief E θ 0 = E.goodPrior := by
  simp [belief]

/-- **Belief at period one.** The belief at the beginning of period `1` is the prior. -/
theorem belief_one : belief E θ 1 = E.goodPrior := by
  simp [belief]

private theorem belief_denom_pos (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl : E.successProb θ ≤ 1) (n : ℕ) :
    0 < E.goodPrior * (1 - E.successProb θ) ^ n + (1 - E.goodPrior) := by
  have : 0 ≤ (1 - E.successProb θ) ^ n := pow_nonneg (by linarith) n
  nlinarith

/-- **Bayes' rule for the beliefs.** Bayes' rule: for `0 ≤ β₀ < 1` and `λ_θ ≤ 1`, after a period `t
≥ 1` of work without success, the belief `β̄_t` becomes `β̄_{t+1} = β̄_t (1 - λ_θ) / (β̄_t (1 - λ_θ)
+ (1 - β̄_t))`. -/
theorem belief_succ (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1) (hl : E.successProb θ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) :
    belief E θ (t + 1) = belief E θ t * (1 - E.successProb θ) /
      (belief E θ t * (1 - E.successProb θ) + (1 - belief E θ t)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hD := belief_denom_pos h0 h1 hl k
  simp only [belief, Nat.add_sub_cancel]
  rw [div_mul_eq_mul_div, one_sub_div hD.ne', ← add_div, div_div_div_cancel_right₀ hD.ne', pow_succ]
  congr 1
  · ring
  · ring

/-- **Beliefs decrease under uninterrupted work.** For `0 ≤ β₀ < 1` and `0 ≤ λ_θ ≤ 1`, the beliefs
after uninterrupted work decrease. -/
theorem belief_antitone (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 ≤ E.successProb θ) (hl1 : E.successProb θ ≤ 1) : Antitone (belief E θ) := by
  intro s t hst
  have hr0 : 0 ≤ 1 - E.successProb θ := by linarith
  have hr1 : 1 - E.successProb θ ≤ 1 := by linarith
  have hpow : (1 - E.successProb θ) ^ (t - 1) ≤ (1 - E.successProb θ) ^ (s - 1) :=
    pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hDs := belief_denom_pos h0 h1 hl1 (s - 1)
  have hDt := belief_denom_pos h0 h1 hl1 (t - 1)
  simp only [belief]
  rw [div_le_div_iff₀ hDt hDs]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hpow), sub_pos.2 h1]

private theorem exists_belief_mul_lt (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost) :
    ∃ N, belief E θ N * E.successProb θ < E.cost := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hc (sub_pos.2 h1))
    (show 1 - E.successProb θ < 1 by linarith)
  refine ⟨n + 1, ?_⟩
  have hD := belief_denom_pos h0 h1 hl1.le n
  have hr : 0 ≤ (1 - E.successProb θ) ^ n := pow_nonneg (by linarith) n
  simp only [belief, Nat.add_sub_cancel]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
  nlinarith [mul_nonneg h0 hr, mul_nonneg (mul_nonneg h0 hr) hl0.le]

private theorem bddAbove_firstBestSet (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost) :
    BddAbove {t : ℕ | E.cost ≤ belief E θ t * E.successProb θ} := by
  obtain ⟨N, hN⟩ := exists_belief_mul_lt h0 h1 hl0 hl1 hc
  refine ⟨N, fun t ht => ?_⟩
  have ht' : E.cost ≤ belief E θ t * E.successProb θ := ht
  by_contra hlt
  have := belief_antitone h0 h1 hl0.le hl1.le (le_of_not_ge hlt)
  have : belief E θ t * E.successProb θ ≤ belief E θ N * E.successProb θ :=
    mul_le_mul_of_nonneg_right this hl0.le
  linarith

/-- **Periods worth working in the first best.** For `0 ≤ β₀ < 1`, `0 < λ_θ < 1`, `c > 0` and `c ≤
β₀ λ_θ`, a period `t ≥ 0` satisfies `c ≤ β̄_t λ_θ` exactly when `t ≤ t̄_θ`. -/
theorem mem_iff_le_firstBestStop (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hne : E.cost ≤ E.goodPrior * E.successProb θ) (t : ℕ) :
    E.cost ≤ belief E θ t * E.successProb θ ↔ t ≤ firstBestStop E θ := by
  have hbdd := bddAbove_firstBestSet h0 h1 hl0 hl1 hc
  have hmem : (0 : ℕ) ∈ {t : ℕ | E.cost ≤ belief E θ t * E.successProb θ} := by
    change E.cost ≤ belief E θ 0 * E.successProb θ
    rwa [belief_zero]
  constructor
  · exact fun ht => le_csSup hbdd ht
  · intro ht
    have hsup := Nat.sSup_mem ⟨0, hmem⟩ hbdd
    have := belief_antitone h0 h1 hl0.le hl1.le ht
    exact le_trans hsup (mul_le_mul_of_nonneg_right this hl0.le)

/-- **The first-best stopping time is the last period worth working.** For `0 ≤ β₀ < 1`, `0 < λ_θ <
1`, `c > 0` and `c ≤ β₀ λ_θ`, `t̄_θ` is the largest `t` with `c ≤ β̄_t λ_θ`. -/
theorem firstBestStop_isGreatest (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hne : E.cost ≤ E.goodPrior * E.successProb θ) :
    IsGreatest {t : ℕ | E.cost ≤ belief E θ t * E.successProb θ} (firstBestStop E θ) :=
  ⟨(mem_iff_le_firstBestStop h0 h1 hl0 hl1 hc hne _).2 le_rfl,
    fun t ht => (mem_iff_le_firstBestStop h0 h1 hl0 hl1 hc hne t).1 ht⟩

/-- **The first-best stopping time is positive.** For `0 ≤ β₀ < 1`, `0 < λ_θ < 1`, `c > 0` and `c ≤
β₀ λ_θ`, `t̄_θ ≥ 1`. -/
theorem one_le_firstBestStop (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hne : E.cost ≤ E.goodPrior * E.successProb θ) : 1 ≤ firstBestStop E θ :=
  (mem_iff_le_firstBestStop h0 h1 hl0 hl1 hc hne 1).1 (by rwa [belief_one])

/-- **Later periods worth working in the first best.** For `0 ≤ β₀ < 1`, `0 < λ_θ < 1` and `c > 0`,
a period `n + 1` satisfies `c ≤ β̄_{n+1} λ_θ` exactly when `n < t̄_θ`, whether or not `c ≤ β₀ λ_θ`.
-/
theorem succ_mem_iff_lt_firstBestStop (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost) (n : ℕ) :
    E.cost ≤ belief E θ (n + 1) * E.successProb θ ↔ n < firstBestStop E θ := by
  by_cases hne : E.cost ≤ E.goodPrior * E.successProb θ
  · rw [mem_iff_le_firstBestStop h0 h1 hl0 hl1 hc hne]
    omega
  · have hlt : ∀ t, belief E θ t * E.successProb θ < E.cost := by
      intro t
      have := belief_antitone h0 h1 hl0.le hl1.le (Nat.zero_le t)
      rw [belief_zero] at this
      nlinarith [mul_le_mul_of_nonneg_right this hl0.le]
    have hempty : {t : ℕ | E.cost ≤ belief E θ t * E.successProb θ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht => absurd (show E.cost ≤ _ from ht) (hlt t).not_ge
    have hzero : firstBestStop E θ = 0 := by
      rw [firstBestStop, hempty, csSup_empty]
      rfl
    rw [hzero]
    exact ⟨fun h => absurd h (hlt (n + 1)).not_ge, fun h => absurd h (Nat.not_lt_zero n)⟩

/-! ### The surplus and the first best -/

/-- **The payoffs add up to the surplus.** For all real parameters, the two payoffs add up to the
surplus. -/
theorem agentPayoff_add_principalPayoff (C : Contract) (a : EffortPlan C.termination) :
    agentPayoff E θ C a + principalPayoff E θ C a = surplus E θ a := by
  simp only [agentPayoff, principalPayoff, surplus, mul_sum]
  rw [← sub_eq_zero]
  calc _ = ∑ i, ((1 - E.goodPrior) * (E.discount ^ (i.val + 1) *
          (C.penalty i - (a i).toNat * E.cost))
        + E.goodPrior * (E.discount ^ (i.val + 1) *
          (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
            ((a i).toNat * (E.successProb θ * C.bonus i - E.cost)
              + (1 - (a i).toNat * E.successProb θ) * C.penalty i))
        - (1 - E.goodPrior) * (E.discount ^ (i.val + 1) * C.penalty i)
        + E.goodPrior * (E.discount ^ (i.val + 1) *
          (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
            ((a i).toNat * E.successProb θ * (1 - C.bonus i)
              - (1 - (a i).toNat * E.successProb θ) * C.penalty i))
        - E.discount ^ (i.val + 1) * (a i).toNat *
          (E.goodPrior * (∏ j ∈ Iio i, (1 - (a j).toNat * E.successProb θ)) *
            (E.successProb θ - E.cost) - (1 - E.goodPrior) * E.cost)) := by
        simp only [sum_add_distrib, sum_sub_distrib]
        ring
    _ = 0 := sum_eq_zero fun i _ => by ring

/-- The surplus of a period of work after `n` periods of work without success. -/
private noncomputable def gain (E : Environment) (θ : Ability) (n : ℕ) : ℝ :=
  E.goodPrior * (1 - E.successProb θ) ^ n * (E.successProb θ - E.cost)
    - (1 - E.goodPrior) * E.cost

private theorem gain_eq (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1) (hl : E.successProb θ ≤ 1)
    (n : ℕ) : gain E θ n = (E.goodPrior * (1 - E.successProb θ) ^ n + (1 - E.goodPrior)) *
      (belief E θ (n + 1) * E.successProb θ - E.cost) := by
  have hD := belief_denom_pos h0 h1 hl n
  simp only [gain, belief, Nat.add_sub_cancel]
  field_simp
  ring

private theorem gain_nonneg (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost) {n : ℕ}
    (hn : n < firstBestStop E θ) : 0 ≤ gain E θ n := by
  rw [gain_eq h0 h1 hl1.le]
  have := (succ_mem_iff_lt_firstBestStop h0 h1 hl0 hl1 hc n).2 hn
  exact mul_nonneg (belief_denom_pos h0 h1 hl1.le n).le (by linarith)

private theorem gain_nonpos (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost) {n : ℕ}
    (hn : firstBestStop E θ ≤ n) : gain E θ n ≤ 0 := by
  rw [gain_eq h0 h1 hl1.le]
  have := mt (succ_mem_iff_lt_firstBestStop h0 h1 hl0 hl1 hc n).1 (by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (belief_denom_pos h0 h1 hl1.le n).le (by linarith)

private theorem prod_range_eq_pow (a : ℕ → Bool) (p : ℝ) (t : ℕ) :
    ∏ s ∈ range t, (1 - ((a s).toNat : ℝ) * p) = (1 - p) ^ Nat.count (a · = true) t := by
  rw [Nat.count_eq_card_filter_range, ← prod_const, prod_filter]
  refine prod_congr rfl fun s _ => ?_
  cases a s <;> simp

/-- An effort plan for a contract with termination date `T`, extended to all periods by shirking. -/
private def extend {T : ℕ} (a : EffortPlan T) (t : ℕ) : Bool :=
  if h : t < T then a ⟨t, h⟩ else false

private theorem surplus_eq_sum_range {T : ℕ} (a : EffortPlan T) :
    surplus E θ a = ∑ t ∈ range T, E.discount ^ (t + 1) * ((extend a t).toNat : ℝ) *
      gain E θ (Nat.count (extend a · = true) t) := by
  rw [surplus, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have hprod : ∏ j ∈ Iio i, (1 - ((a j).toNat : ℝ) * E.successProb θ) =
      ∏ s ∈ range i.val, (1 - ((extend a s).toNat : ℝ) * E.successProb θ) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
    refine prod_congr rfl fun j _ => ?_
    simp [extend, j.isLt]
  rw [hprod, prod_range_eq_pow]
  simp [extend, i.isLt, gain]

/-- The surplus of a plan, given `n` earlier periods of work without success. -/
private noncomputable def surplusFrom (E : Environment) (θ : Ability) (a : ℕ → Bool) (n T : ℕ) :
    ℝ :=
  ∑ t ∈ range T, E.discount ^ (t + 1) * ((a t).toNat : ℝ) * gain E θ (n + Nat.count (a · = true) t)

private theorem surplusFrom_succ (a : ℕ → Bool) (n T : ℕ) :
    surplusFrom E θ a n (T + 1) = E.discount * (a 0).toNat * gain E θ n +
      E.discount * surplusFrom E θ (fun t => a (t + 1)) (n + (a 0).toNat) T := by
  have hw : ∀ t, n + Nat.count (a · = true) (t + 1) =
      n + (a 0).toNat + Nat.count (fun s => a (s + 1) = true) t := by
    intro t
    rw [Nat.count_succ']
    cases a 0
    · simp
    · simp only [Bool.toNat_true, ite_true]
      omega
  rw [surplusFrom, sum_range_succ', surplusFrom, mul_sum, Nat.count_zero, add_zero, pow_one,
    add_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [hw, pow_succ]
  ring

/-- The surplus of working in each period, until success, after `n` periods of work without
success, as long as fewer than `t̄_θ` periods have been worked in all. -/
private noncomputable def bound (E : Environment) (θ : Ability) (n : ℕ) : ℝ :=
  ∑ k ∈ range (firstBestStop E θ - n), E.discount ^ (k + 1) * gain E θ (n + k)

private theorem bound_nonneg (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hδ : 0 ≤ E.discount) (n : ℕ) : 0 ≤ bound E θ n :=
  sum_nonneg fun k hk => mul_nonneg (pow_nonneg hδ _)
    (gain_nonneg h0 h1 hl0 hl1 hc (by simp only [mem_range] at hk; omega))

private theorem bound_eq_of_lt {n : ℕ} (hn : n < firstBestStop E θ) :
    bound E θ n = E.discount * gain E θ n + E.discount * bound E θ (n + 1) := by
  rw [bound, show firstBestStop E θ - n = firstBestStop E θ - (n + 1) + 1 by omega,
    sum_range_succ', bound, mul_sum]
  simp only [zero_add, pow_one, add_zero]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [show n + (k + 1) = n + 1 + k by ring, pow_succ]
  ring

private theorem bound_eq_zero {n : ℕ} (hn : firstBestStop E θ ≤ n) : bound E θ n = 0 := by
  rw [bound, show firstBestStop E θ - n = 0 by omega, range_zero, sum_empty]

private theorem surplusFrom_le_bound (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hδ0 : 0 ≤ E.discount) (hδ1 : E.discount ≤ 1) (T : ℕ) :
    ∀ (a : ℕ → Bool) (n : ℕ), surplusFrom E θ a n T ≤ bound E θ n := by
  induction T with
  | zero =>
    intro a n
    simpa [surplusFrom] using bound_nonneg h0 h1 hl0 hl1 hc hδ0 n
  | succ T ih =>
    intro a n
    rw [surplusFrom_succ]
    have hB := bound_nonneg h0 h1 hl0 hl1 hc hδ0 n
    cases ha : a 0 with
    | false =>
      have := ih (fun t => a (t + 1)) n
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left this hδ0]
    | true =>
      have := ih (fun t => a (t + 1)) (n + 1)
      simp only [Bool.toNat_true, Nat.cast_one, mul_one]
      rcases lt_or_ge n (firstBestStop E θ) with hn | hn
      · rw [bound_eq_of_lt hn]
        nlinarith [mul_le_mul_of_nonneg_left this hδ0]
      · rw [bound_eq_zero hn]
        rw [bound_eq_zero (by omega)] at this
        have hg := gain_nonpos h0 h1 hl0 hl1 hc hn
        nlinarith [mul_le_mul_of_nonneg_left this hδ0, mul_nonpos_of_nonneg_of_nonpos hδ0 hg]

/-- **Surplus of working until the first-best stopping time.** For all real parameters, the plan
that works in each of the first `t̄_θ` periods has the surplus `S̄_θ`. -/
theorem surplus_allWork_firstBestStop :
    surplus E θ (fun _ : Fin (firstBestStop E θ) => true) = firstBestSurplus E θ := by
  rw [surplus, firstBestSurplus, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [prod_const, Fin.card_Iio]

/-- **Surplus of a first-best contract and plan.** For all real parameters, a plan that works in
every period of a contract lasting `t̄_θ` periods has the surplus `S̄_θ`. -/
theorem surplus_eq_firstBestSurplus {T : ℕ} {a : EffortPlan T} (hT : T = firstBestStop E θ)
    (ha : ∀ i, a i = true) : surplus E θ a = firstBestSurplus E θ := by
  subst hT
  obtain rfl : a = fun _ => true := funext ha
  exact surplus_allWork_firstBestStop

/-- **The first-best surplus bounds every surplus.** For `0 ≤ β₀ < 1`, `0 < λ_θ < 1`, `c > 0` and `0
≤ δ ≤ 1`, no contract length and no effort plan has a surplus above `S̄_θ`. -/
theorem surplus_le_firstBestSurplus (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hl0 : 0 < E.successProb θ) (hl1 : E.successProb θ < 1) (hc : 0 < E.cost)
    (hδ0 : 0 ≤ E.discount) (hδ1 : E.discount ≤ 1) {T : ℕ} (a : EffortPlan T) :
    surplus E θ a ≤ firstBestSurplus E θ := by
  have h := surplusFrom_le_bound h0 h1 hl0 hl1 hc hδ0 hδ1 T (extend a) 0
  rw [surplus_eq_sum_range]
  simpa [surplusFrom, bound, firstBestSurplus, gain] using h

/-! ### The benchmarks without moral hazard or without adverse selection -/

/-- **A bound on the principal's value.** For `0 ≤ β₀ < 1`, `0 ≤ μ₀ ≤ 1`, `0 < λ_θ < 1` for both
abilities, `c > 0` and `0 ≤ δ ≤ 1`, a menu satisfying the participation constraints has a value of
at most `μ₀ S̄_H + (1 - μ₀) S̄_L`. -/
theorem principalValue_le_of_isIndividuallyRational (h0 : 0 ≤ E.goodPrior) (h1 : E.goodPrior < 1)
    (hμ0 : 0 ≤ E.highPrior) (hμ1 : E.highPrior ≤ 1) (hl0 : ∀ θ, 0 < E.successProb θ)
    (hl1 : ∀ θ, E.successProb θ < 1) (hc : 0 < E.cost) (hδ0 : 0 ≤ E.discount)
    (hδ1 : E.discount ≤ 1) {m : Menu} (hm : m.IsIndividuallyRational E) :
    m.principalValue E ≤
      E.highPrior * firstBestSurplus E .high + (1 - E.highPrior) * firstBestSurplus E .low := by
  have key : ∀ θ, principalPayoff E θ (m.contract θ) (m.plan θ) ≤ firstBestSurplus E θ := by
    intro θ
    have hsum := agentPayoff_add_principalPayoff (E := E) (θ := θ) (m.contract θ) (m.plan θ)
    have hS := surplus_le_firstBestSurplus h0 h1 (hl0 θ) (hl1 θ) hc hδ0 hδ1 (m.plan θ)
    linarith [hm θ]
  rw [Menu.principalValue]
  have hH := mul_le_mul_of_nonneg_left (key .high) hμ0
  have hL := mul_le_mul_of_nonneg_left (key .low) (sub_nonneg.2 hμ1)
  linarith

/-- **Value of a first-best menu that leaves no rent.** For all real parameters, a menu that
implements the first best and leaves both abilities a payoff of zero has the value `μ₀ S̄_H + (1 -
μ₀) S̄_L`. -/
theorem Menu.principalValue_eq_of_implementsFirstBest {m : Menu} (hfb : m.ImplementsFirstBest E)
    (hext : m.ExtractsAllSurplus E) : m.principalValue E =
      E.highPrior * firstBestSurplus E .high + (1 - E.highPrior) * firstBestSurplus E .low := by
  have key : ∀ θ, principalPayoff E θ (m.contract θ) (m.plan θ) = firstBestSurplus E θ := by
    intro θ
    have hsum := agentPayoff_add_principalPayoff (E := E) (θ := θ) (m.contract θ) (m.plan θ)
    rw [hext θ, zero_add] at hsum
    rw [hsum]
    exact surplus_eq_firstBestSurplus (hfb θ).1 (hfb θ).2
  rw [Menu.principalValue, key, key]

/-- The contract of length `T` that pays the cost of effort in every period, success or not. -/
private noncomputable def reimbursement (E : Environment) (T : ℕ) : Contract :=
  ⟨T, 0, fun _ => E.cost, fun _ => E.cost⟩

private theorem agentPayoff_reimbursement (θ : Ability) (T : ℕ) :
    agentPayoff E θ (reimbursement E T) (fun _ => true) = 0 := by
  simp only [agentPayoff, reimbursement, Bool.toNat_true, Nat.cast_one, one_mul, sub_self,
    mul_zero, sum_const_zero, add_zero, zero_add]
  rw [mul_eq_zero]
  right
  exact sum_eq_zero fun i _ => by ring

/-- The contract that sells the project to an agent of ability `θ` at the first-best surplus. -/
private noncomputable def sale (E : Environment) (θ : Ability) : Contract :=
  ⟨firstBestStop E θ, -firstBestSurplus E θ, fun _ => 1, fun _ => 0⟩

private theorem agentPayoff_sale (θ : Ability) (a : EffortPlan (sale E θ).termination) :
    agentPayoff E θ (sale E θ) a = -firstBestSurplus E θ + surplus E θ a := by
  simp only [agentPayoff, sale, surplus, mul_sum]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **First best without moral hazard.** In an admissible environment in which experimentation is
efficient and there is no moral hazard (effort observable and contractible), some optimal menu of
the corresponding program implements the first best and leaves both abilities a payoff of zero.
The hypothesis that experimentation is efficient, the source's Assumption 1 (p. 1047) under which
its Theorem 1 is stated, is kept from the source; the conclusion holds without it.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 3.2,
pp. 1048–1049, and Theorem 1, p. 1049)][halac2016optimal]. -/
theorem firstBest_of_contractibleEffort (hE : E.IsAdmissible) (_hc : E.ExperimentationIsEfficient) :
    ∃ m, IsOptimalFor E (Menu.IsFeasibleWithContractibleEffort E) m ∧
      m.ImplementsFirstBest E ∧ m.ExtractsAllSurplus E := by
  -- The menu used is that of the two contracts which pay the cost `c` of effort in each period
  -- until success or the termination date, and last the first-best stopping times.
  have hl0 : ∀ θ, 0 < E.successProb θ := fun θ => by
    cases θ
    · exact hE.successProb_low_pos
    · exact hE.successProb_low_pos.trans hE.successProb_low_lt_high
  have hl1 : ∀ θ, E.successProb θ < 1 := fun θ => by
    cases θ
    · exact hE.successProb_low_lt_high.trans hE.successProb_high_lt_one
    · exact hE.successProb_high_lt_one
  let m : Menu := ⟨fun θ => reimbursement E (firstBestStop E θ), fun _ _ => true⟩
  have hU : ∀ θ θ', agentPayoff E θ (m.contract θ') (m.plan θ') = 0 :=
    fun θ θ' => agentPayoff_reimbursement θ (firstBestStop E θ')
  have hfb : m.ImplementsFirstBest E := fun θ => ⟨rfl, fun _ => rfl⟩
  refine ⟨m, ⟨⟨fun θ => (hU θ θ).ge, fun θ θ' => by rw [hU θ θ', hU θ θ]⟩, fun m' hm' => ?_⟩,
    hfb, fun θ => hU θ θ⟩
  rw [Menu.principalValue_eq_of_implementsFirstBest hfb fun θ => hU θ θ]
  exact principalValue_le_of_isIndividuallyRational hE.goodPrior_pos.le hE.goodPrior_lt_one
    hE.highPrior_pos.le hE.highPrior_lt_one.le hl0 hl1 hE.cost_pos hE.discount_pos.le
    hE.discount_le_one hm'.1

/-- **First best without adverse selection.** In an admissible environment in which experimentation
is efficient and there is no adverse selection (ability known), some optimal menu of the
corresponding program implements the first best and leaves both abilities a payoff of zero. The
hypothesis that experimentation is efficient, the source's Assumption 1 (p. 1047) under which its
Theorem 1 is stated, is kept from the source; the conclusion holds without it.

Source: [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 3.2,
pp. 1048–1049, and Theorem 1, p. 1049)][halac2016optimal]. -/
theorem firstBest_of_knownAbility (hE : E.IsAdmissible) (_hc : E.ExperimentationIsEfficient) :
    ∃ m, IsOptimalFor E (Menu.IsFeasibleWithKnownAbility E) m ∧
      m.ImplementsFirstBest E ∧ m.ExtractsAllSurplus E := by
  -- The menu used sells the project to each ability `θ` at its first-best surplus: a bonus of `1`
  -- on success in each of the periods `1, …, t̄_θ`, no penalty, and the up-front transfer `-S̄_θ`.
  have hl0 : ∀ θ, 0 < E.successProb θ := fun θ => by
    cases θ
    · exact hE.successProb_low_pos
    · exact hE.successProb_low_pos.trans hE.successProb_low_lt_high
  have hl1 : ∀ θ, E.successProb θ < 1 := fun θ => by
    cases θ
    · exact hE.successProb_low_lt_high.trans hE.successProb_high_lt_one
    · exact hE.successProb_high_lt_one
  let m : Menu := ⟨fun θ => sale E θ, fun _ _ => true⟩
  have hU : ∀ θ, agentPayoff E θ (m.contract θ) (m.plan θ) = 0 := by
    intro θ
    change agentPayoff E θ (sale E θ) (fun _ => true) = 0
    rw [agentPayoff_sale, show surplus E θ (fun _ : Fin (sale E θ).termination => true) =
      firstBestSurplus E θ from surplus_allWork_firstBestStop, neg_add_cancel]
  have hfb : m.ImplementsFirstBest E := fun θ => ⟨rfl, fun _ => rfl⟩
  have hIC : m.IsEffortIncentiveCompatible E := by
    intro θ a
    rw [hU θ]
    change agentPayoff E θ (sale E θ) a ≤ 0
    rw [agentPayoff_sale]
    linarith [surplus_le_firstBestSurplus hE.goodPrior_pos.le hE.goodPrior_lt_one (hl0 θ) (hl1 θ)
      hE.cost_pos hE.discount_pos.le hE.discount_le_one a]
  refine ⟨m, ⟨⟨hIC, fun θ => (hU θ).ge⟩, fun m' hm' => ?_⟩, hfb, hU⟩
  rw [Menu.principalValue_eq_of_implementsFirstBest hfb hU]
  exact principalValue_le_of_isIndividuallyRational hE.goodPrior_pos.le hE.goodPrior_lt_one
    hE.highPrior_pos.le hE.highPrior_lt_one.le hl0 hl1 hE.cost_pos hE.discount_pos.le
    hE.discount_le_one hm'.2

end Domains.Economics.ContractingForExperimentation
