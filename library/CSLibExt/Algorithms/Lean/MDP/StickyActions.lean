/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Planning with sticky actions

With sticky actions, the environment executes, with probability $\zeta$, the last executed action
again instead of the chosen one. They are defined for test environments of reinforcement learning in
Section 5.2 of Machado et al. (see the references). Does the agent now have to look at its last
action? What happens to the best policy, to its value, and to a fixed list of actions?

Let $M$ be a Markov decision process with a finite set of states $S$, a finite nonempty set of
actions $A$, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$, let $0 \le \gamma <
1$ be the discount and $0 \le \zeta \le 1$. Let $b$ be the last executed action. The agent chooses
$a$; with probability $1 - \zeta$ the environment accepts this choice and with probability $\zeta$
it repeats $b$; the reward, the next state and the next last action follow the executed action. So
the pair $(s, b)$ is the state of a Markov decision process on $S \times A$, with the rewards $(1 -
\zeta) r(s, a) + \zeta r(s, b)$ and the transition probabilities $(1 - \zeta) P(s, a, s') [b' = a] +
\zeta P(s, b, s') [b' = b]$ from $(s, b)$ under $a$ to $(s', b')$. Optimal values and values of
policies below are those of this process.

* `sticky`, `stochastic_sticky`: the process on pairs, which is stochastic.
* `stickyQBellman`, `stickyQBellman_contracting`, `stickyQ`, `stickyQBellman_stickyQ`,
  `eq_stickyQ_of_stickyQBellman_eq`: there is exactly one $q : S \times A \to \mathbb{R}$, the
  values of executed actions, with $q(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') y(s', a)$ for
  the target $y(s', a) = (1 - \zeta) \max_{a'} q(s', a') + \zeta q(s', a)$.
* `optimalValue_sticky`: the optimal value at $(s, b)$ is
  $(1 - \zeta) \max_a q(s, a) + \zeta q(s, b)$.
* `policyValue_sticky_eq_optimalValue`, `exists_policyValue_sticky_eq_optimalValue`,
  `policyValue_sticky_lt`: a policy that chooses at every pair $(s, b)$ an action of largest $q(s,
  \cdot)$ is optimal, so some optimal policy looks only at $s$; for $\zeta < 1$ a policy that at
  $(s, b)$ chooses an action that is not of largest $q(s, \cdot)$ has a strictly smaller value at
  $(s, b)$.
* `optimalValue_sticky_le`, `optimalValue_sticky_zero`, `optimalValue_sticky_one`: stickiness never
  raises the optimal value; for $\zeta = 0$ it is the optimal value of $M$ at $s$, for $\zeta = 1$
  the value of choosing $b$ for ever.
* `cycleMDP`, `stochastic_cycleMDP`, `stickyQ_cycleMDP`, `cycleMDP_best_changes`: on two states with
  exact numbers, the best policy for $\zeta = 0$ is not optimal for $\zeta = 1/2$, and the other way
  round.
* `executed`, `measureReal_executed_eq`: with independent coins, a fixed list $a_1, \dots, a_n$
  after the last action $a_0$ is executed exactly with probability $(1 - \zeta)^c$, where $c$ is the
  number of $t < n$ with $a_{t+1} \ne a_t$.

**Reading.** In this setting an optimal policy can act on the state $s$ alone, but the optimal value
at $(s, b)$ can depend on the last action $b$. The equation for the values of executed actions uses
the target $(1 - \zeta) \max_{a'} q(s', a') + \zeta q(s', a)$; the plain target $\max_{a'} q(s',
a')$ is the case $\zeta = 0$, the process without stickiness. Stickiness never raises the optimal
value, and the best policy can change with $\zeta$. A memorized list of actions is executed exactly
with probability $(1 - \zeta)^c$: only the changes of action count, not the length of the list. Not
claimed: learning rates, function approximation, partial observation.

## References

* M. C. Machado, M. G. Bellemare, E. Talvitie, J. Veness, M. Hausknecht and M. Bowling, *Revisiting
  the Arcade Learning Environment: Evaluation Protocols and Open Problems for General Agents*,
  Journal of Artificial Intelligence Research 61 (2018), 523–562, Section 5.2 (not read;
  unverified).
* R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework for temporal
  abstraction in reinforcement learning*, Artificial Intelligence 112 (1999), 181–211, Section 6,
  pp. 204–205 (not read; unverified).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994,
  Section 6.3 (not read; unverified).
* R. Bellman, *Dynamic Programming*, Princeton University Press, 1957 (not read; unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section 1.1.3), pp.
  3–7 (not read; unverified).
* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning 16
  (1994), Section 7 (in cost form) (not read; unverified).
* C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992), Section
  2 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.StickyActions

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory ProbabilityTheory

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A]

/-- **Process with sticky actions.** For a Markov decision process $M$ with states $S$, actions $A$,
real rewards $r(s, a)$ and real transition values $P(s, a, s')$, and a real $\zeta$, the Markov
decision process on the pairs $(s, b)$ of a state and the last executed action, with actions $A$,
rewards $(1 - \zeta) r(s, a) + \zeta r(s, b)$ and transition values
$(1 - \zeta) P(s, a, s') [b' = a] + \zeta P(s, b, s') [b' = b]$ from $(s, b)$ under the chosen
action $a$ to $(s', b')$, where $[\cdot]$ is $1$ for a true statement and $0$ otherwise. For
$0 \le \zeta \le 1$ and stochastic transitions: with probability $\zeta$ the last executed action
$b$ is executed again instead of $a$; the reward is the mean reward of the executed action, and the
next pair is the next state with the executed action.

Source: introduced here: the encoding on pairs. The rule of sticky actions, by which the environment
executes the chosen action with probability $1 - \zeta$ and the previously executed action with
probability $\zeta$, is from M. C. Machado, M. G. Bellemare, E. Talvitie, J. Veness, M. Hausknecht
and M. Bowling, *Revisiting the Arcade Learning Environment: Evaluation Protocols and Open Problems
for General Agents*, Journal of Artificial Intelligence Research 61 (2018), 523–562, Section 5.2
(not read; unverified). -/
def sticky (M : MDP S A ℝ) (ζ : ℝ) : MDP (S × A) A ℝ where
  reward p a := (1 - ζ) * M.reward p.1 a + ζ * M.reward p.1 p.2
  prob p a p' := (1 - ζ) * M.prob p.1 a p'.1 * (if p'.2 = a then 1 else 0) +
    ζ * M.prob p.1 p.2 p'.1 * (if p'.2 = p.2 then 1 else 0)

omit [Nonempty A] in
/-- One step of the pair process splits into the chosen and the repeated action. -/
private theorem sum_sticky_prob_mul (M : MDP S A ℝ) (ζ : ℝ) (V : S × A → ℝ) (s : S) (b a : A) :
    ∑ p', (sticky M ζ).prob (s, b) a p' * V p' =
      (1 - ζ) * ∑ s', M.prob s a s' * V (s', a) + ζ * ∑ s', M.prob s b s' * V (s', b) := by
  simp only [sticky, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s' _ ↦ ?_ <;> ring

omit [Nonempty A] in
/-- The action value of the pair process. -/
private theorem qValue_sticky (M : MDP S A ℝ) (ζ γ : ℝ) (V : S × A → ℝ) (s : S) (b a : A) :
    qValue (sticky M ζ) γ V (s, b) a =
      (1 - ζ) * (M.reward s a + γ * ∑ s', M.prob s a s' * V (s', a)) +
        ζ * (M.reward s b + γ * ∑ s', M.prob s b s' * V (s', b)) := by
  rw [qValue, sum_sticky_prob_mul]
  simp only [sticky]
  ring

omit [Nonempty A] in
/-- **For a Markov decision process with finitely many states and actions and stochastic
transitions, and $0 \le \zeta \le 1$, the process with sticky actions is stochastic.** Let $M$ be a
Markov decision process with a finite set of states and a finite set of actions, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \zeta \le 1$. Then the transition values of the process with sticky actions are nonnegative
and sum to $1$ over the next pairs.

Source: derived here. -/
theorem stochastic_sticky {M : MDP S A ℝ} (hM : M.Stochastic) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) : (sticky M ζ).Stochastic := by
  refine ⟨fun p a p' ↦ ?_, fun p a ↦ ?_⟩
  · simp only [sticky]
    have h1 := hM.1 p.1 a p'.1
    have h2 := hM.1 p.1 p.2 p'.1
    have h3 : 0 ≤ 1 - ζ := by linarith
    split_ifs <;> positivity
  · have h := sum_sticky_prob_mul M ζ 1 p.1 p.2 a
    simp only [Pi.one_apply, mul_one, hM.2, Prod.mk.eta] at h
    rw [h]
    ring

/-- **Operator of the values of executed actions.** For a Markov decision process $M$ with a finite
set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and real transition
values $P(s, a, s')$, and reals $\gamma$ and $\zeta$, the operator $T$ sends
$q : S \times A \to \mathbb{R}$ to

$$(Tq)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')
  \Bigl((1 - \zeta) \max_{a'} q(s', a') + \zeta q(s', a)\Bigr).$$

For stochastic transitions and $0 \le \zeta \le 1$, the continuation term at $s'$ uses $\max_{a'}
q(s', a')$ on the branch that accepts a maximizing choice (probability $1 - \zeta$) and $q(s', a)$
on the branch that repeats $a$ (probability $\zeta$).

Source: for stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, the intra-option
Bellman operator of R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework
for temporal abstraction in reinforcement learning*, Artificial Intelligence 112 (1999), 181–211,
Section 6, p. 204, equation (20) (not read; unverified), for the options that each repeat one action
$a$ and terminate with probability $1 - \zeta$ after every step, one such option for every
action. -/
noncomputable def stickyQBellman (M : MDP S A ℝ) (γ ζ : ℝ) (q : S × A → ℝ) : S × A → ℝ :=
  fun p => M.reward p.1 p.2 +
    γ * ∑ s', M.prob p.1 p.2 s' * ((1 - ζ) * qMax q s' + ζ * q (s', p.2))

variable {M : MDP S A ℝ} {γ ζ : ℝ}

omit [Fintype S] [DecidableEq A] in
/-- An affine function of the values with a nonnegative slope is largest at the best value. -/
private theorem sup'_affine (q : S × A → ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ c * q (s, a) + d) = c * qMax q s + d := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have : q (s, a) ≤ qMax q s := Finset.le_sup' (fun b ↦ q (s, b)) (Finset.mem_univ a)
    nlinarith
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b ↦ q (s, b)
    change c * Finset.univ.sup' Finset.univ_nonempty (fun b ↦ q (s, b)) + d ≤ _
    rw [ha]
    exact Finset.le_sup' (fun a ↦ c * q (s, a) + d) (Finset.mem_univ a)

omit [DecidableEq A] in
/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, the
operator of the values of executed actions is a contraction with factor $\gamma$ in the maximum
norm.** Let $M$ be a Markov decision process with a finite set of states $S$, a finite nonempty set
of actions $A$, real rewards and transition probabilities that are nonnegative and sum to $1$, let
$0 \le \gamma < 1$ and $0 \le \zeta \le 1$, and let $T$ be the operator of the values of executed
actions. Then $\max_{s, a} |(Tq)(s, a) - (Tq')(s, a)| \le \gamma \max_{s, a} |q(s, a) - q'(s, a)|$
for all $q, q' : S \times A \to \mathbb{R}$, with both maximum norms read as $0$ when $S$ is empty.

Source: for the options that each repeat one action $a$ and terminate with probability $1 - \zeta$
after every step, the distance in the maximum norm from $Tq$ to the optimal option values $Q^*_O$ is
at most $\gamma$ times the distance from $q$ to $Q^*_O$: R. S. Sutton, D. Precup and S. Singh,
*Between MDPs and semi-MDPs: A framework for temporal abstraction in reinforcement learning*,
Artificial Intelligence 112 (1999), 181–211, Section 6, p. 205 (not read; unverified). For $\zeta =
0$ this is the contraction of the Q-form Bellman optimality operator: J. N. Tsitsiklis,
*Asynchronous stochastic approximation and Q-learning*, Machine Learning 16 (1994), Section 7 (in
cost form) (not read; unverified). Derived here: the contraction between any two $q$ and $q'$ for $0
< \zeta \le 1$, with its proof. -/
theorem stickyQBellman_contracting (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) : ContractingWith γ.toNNReal (stickyQBellman M γ ζ) := by
  have e : ∀ (q : S × A → ℝ) (p : S × A), stickyQBellman M γ ζ q p =
      (1 - ζ) * qBellman M γ q p + ζ * qValue M γ (fun s' ↦ q (s', p.2)) p.1 p.2 := by
    intro q p
    have hs : ∑ s', M.prob p.1 p.2 s' * ((1 - ζ) * qMax q s' + ζ * q (s', p.2)) =
        (1 - ζ) * ∑ s', M.prob p.1 p.2 s' * qMax q s' +
          ζ * ∑ s', M.prob p.1 p.2 s' * q (s', p.2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    simp only [stickyQBellman, qBellman, qValue, hs]
    ring
  have hT : ∀ (q q' : S × A → ℝ) (d : ℝ), (∀ p, |q p - q' p| ≤ d) →
      ∀ p, |stickyQBellman M γ ζ q p - stickyQBellman M γ ζ q' p| ≤ γ * d := by
    intro q q' d h p
    rw [e, e, show ∀ a b c d' : ℝ, (1 - ζ) * a + ζ * b - ((1 - ζ) * c + ζ * d') =
      (1 - ζ) * (a - c) + ζ * (b - d') from fun a b c d' ↦ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ζ), abs_of_nonneg hζ0]
    have h1 := mul_le_mul_of_nonneg_left (abs_qBellman_sub_le hM hγ0 h p)
      (by linarith : 0 ≤ 1 - ζ)
    have h2 := mul_le_mul_of_nonneg_left
      (abs_qValue_sub_le hM hγ0 (fun s' ↦ h (s', p.2)) p.1 p.2) hζ0
    linarith
  refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun q q' ↦ ?_⟩
  rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
  intro p
  rw [Real.dist_eq]
  exact hT q q' _ (fun p' ↦ by rw [← Real.dist_eq]; exact dist_le_pi_dist q q' p') p

/-- **Values of executed actions.** For a Markov decision process with a finite set of states, a
finite nonempty set of actions, real rewards and stochastic transitions, $0 \le \gamma < 1$ and
$0 \le \zeta \le 1$, the unique fixed point $q$ of the operator of the values of executed actions,
from the Banach fixed point theorem.

Source: for stochastic transitions and $0 \le \zeta \le 1$, the optimal option values $Q^*_O$ of R.
S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework for temporal abstraction
in reinforcement learning*, Artificial Intelligence 112 (1999), 181–211, Section 6, pp. 204–205 (not
read; unverified), for the options that each repeat one action $a$ and terminate with probability
$1 - \zeta$ after every step. -/
noncomputable def stickyQ (M : MDP S A ℝ) (γ ζ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) : S × A → ℝ :=
  ContractingWith.fixedPoint _ (stickyQBellman_contracting hM hγ0 hγ1 hζ0 hζ1)

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
include hM hγ0 hγ1 hζ0 hζ1

omit [DecidableEq A] in
/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, the
values $q$ of executed actions solve $q(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') y(s', a)$
with the target $y(s', a) = (1 - \zeta) \max_{a'} q(s', a') + \zeta q(s', a)$.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite nonempty set of actions $A$, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
let $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, and let $q$ be the values of executed actions. Then
$Tq = q$ for the operator $T$ of the values of executed actions: for every state $s$ and action $a$,

$$q(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')
  \Bigl((1 - \zeta) \max_{a'} q(s', a') + \zeta q(s', a)\Bigr).$$

Source: this is the case, for the options that each repeat one action $a$ and terminate with
probability $1 - \zeta$ after every step, of the intra-option Bellman equation (20), satisfied by
the optimal option values $Q^*_O$, of R. S. Sutton, D. Precup and S. Singh, *Between MDPs and
semi-MDPs: A framework for temporal abstraction in reinforcement learning*, Artificial Intelligence
112 (1999), 181–211, Section 6, p. 204 (not read; unverified); for $\zeta = 0$ it is the fixed-point
property of the optimal action values, C. J. C. H. Watkins and P. Dayan, *Technical Note:
Q-Learning*, Machine Learning 8 (1992), Section 2 (not read; unverified). -/
theorem stickyQBellman_stickyQ :
    stickyQBellman M γ ζ (stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1) = stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 :=
  ContractingWith.fixedPoint_isFixedPt (stickyQBellman_contracting hM hγ0 hγ1 hζ0 hζ1)

omit [DecidableEq A] in
/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, every
solution of the equation of the values of executed actions is $q$.** Let $M$ be a Markov decision
process with a finite set of states $S$, a finite nonempty set of actions $A$, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$ and $0 \le \zeta \le 1$. If $q' : S \times A \to \mathbb{R}$ satisfies
$q'(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') y'(s', a)$ for all $s$ and $a$, with
$y'(s', a) = (1 - \zeta) \max_{a'} q'(s', a') + \zeta q'(s', a)$, then $q'$ is the values $q$ of
executed actions.

Source: derived here. It also follows (not formalized) from the contraction toward the optimal
option values $Q^*_O$ of the options that each repeat one action $a$ and terminate with probability
$1 - \zeta$ after every step, R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A
framework for temporal abstraction in reinforcement learning*, Artificial Intelligence 112 (1999),
181–211, Section 6, p. 205 (not read; unverified): a fixed point $q'$ satisfies $\max|q' - Q^*_O|
\le \gamma \max|q' - Q^*_O|$. -/
theorem eq_stickyQ_of_stickyQBellman_eq {q : S × A → ℝ} (h : stickyQBellman M γ ζ q = q) :
    q = stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 :=
  ContractingWith.fixedPoint_unique (stickyQBellman_contracting hM hγ0 hγ1 hζ0 hζ1) h

omit hM hγ0 hγ1 hζ0 hζ1 in
/-- Against the values built from a fixed point `q` for the repeat probability `ζ`, the action
values of the pair process for `ζ'` mix the values of the chosen and of the last action. -/
private theorem qValue_sticky_of_fixed {q : S × A → ℝ} (hq : stickyQBellman M γ ζ q = q)
    (ζ' : ℝ) (s : S) (b a : A) :
    qValue (sticky M ζ') γ (fun p ↦ (1 - ζ) * qMax q p.1 + ζ * q p) (s, b) a =
      (1 - ζ') * q (s, a) + ζ' * q (s, b) := by
  rw [qValue_sticky]
  have h1 := congrFun hq (s, a)
  have h2 := congrFun hq (s, b)
  simp only [stickyQBellman] at h1 h2
  rw [h1, h2]

omit hM hγ0 hγ1 hζ0 in
/-- The values built from a fixed point solve the Bellman equation of the pair process. -/
private theorem bellman_sticky_of_fixed {q : S × A → ℝ} (hq : stickyQBellman M γ ζ q = q) :
    bellman (sticky M ζ) γ (fun p ↦ (1 - ζ) * qMax q p.1 + ζ * q p) =
      fun p ↦ (1 - ζ) * qMax q p.1 + ζ * q p := by
  funext ⟨s, b⟩
  simp only [bellman, qValue_sticky_of_fixed hq]
  exact sup'_affine q (by linarith) _ s

/-- The optimal value of the pair process, as a function. -/
private theorem optimalValue_sticky_eq :
    optimalValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 =
      fun p ↦ (1 - ζ) * qMax (stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1) p.1 +
        ζ * stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 p :=
  (eq_optimalValue_of_bellman_eq _ hγ0 hγ1
    (bellman_sticky_of_fixed hζ1 (stickyQBellman_stickyQ hM hγ0 hγ1 hζ0 hζ1))).symm

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, the
optimal value of the process with sticky actions at the pair $(s, b)$ is
$(1 - \zeta) \max_a q(s, a) + \zeta q(s, b)$.** Let $M$ be a Markov decision process with a finite
set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$
and $0 \le \zeta \le 1$, and let $q$ be the values of executed actions. Then for every state $s$ and
last action $b$ the optimal value $V^*_\zeta$ of the process with sticky actions satisfies

$$V^*_\zeta(s, b) = (1 - \zeta) \max_a q(s, a) + \zeta q(s, b).$$

Source: derived here, except that for $\zeta = 0$, where $q$ is the optimal action values of $M$ and
the optimal value at $(s, b)$ is the optimal value $V^*(s)$ of $M$ at $s$, it is the identity
$V^*(s) = \max_a q(s, a)$: C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine
Learning 8 (1992), Section 2 ($V^*(x) = \max_a Q^*(x, a)$) (not read; unverified). -/
theorem optimalValue_sticky (s : S) (b : A) :
    optimalValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 (s, b) =
      (1 - ζ) * qMax (stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1) s +
        ζ * stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 (s, b) := by
  rw [optimalValue_sticky_eq hM hγ0 hγ1 hζ0 hζ1]

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, a policy
that chooses at every pair $(s, b)$ an action of largest $q(s, \cdot)$ is optimal for the process
with sticky actions.** Let $M$ be a Markov decision process with a finite set of states $S$, a
finite nonempty set of actions $A$, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$ and
$0 \le \zeta \le 1$, and let $q$ be the values of executed actions. Let $\pi$ be a deterministic
stationary policy of the process with sticky actions such that $q(s, \pi(s, b)) = \max_a q(s, a)$
for every state $s$ and last action $b$. Then the value of $\pi$ is the optimal value at every pair.
The choice at $(s, b)$ needs only $s$.

Source: derived here, except that it is the case, for the process on pairs, that a policy greedy for
the optimal value of the pair process is optimal, since an action of largest $q(s, \cdot)$ maximizes
the action value $(1 - \zeta) q(s, a) + \zeta q(s, b)$ of the pair process: M. L. Puterman, *Markov
Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 6.3 (not read;
unverified); R. Bellman, *Dynamic Programming*, Princeton University Press, 1957 (not read;
unverified); A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning:
Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section
1.1.3), pp. 3–7 (the source works with rewards in $[0, 1]$) (not read; unverified). -/
theorem policyValue_sticky_eq_optimalValue (π : S × A → A)
    (hπ : ∀ s b, stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 (s, π (s, b)) =
      qMax (stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1) s) :
    policyValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 π =
      optimalValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 := by
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 π ?_).symm
  rw [optimalValue_sticky_eq hM hγ0 hγ1 hζ0 hζ1]
  funext ⟨s, b⟩
  simp only [policyBellman, qValue_sticky_of_fixed (stickyQBellman_stickyQ hM hγ0 hγ1 hζ0 hζ1),
    hπ]

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta \le 1$, some
policy that looks only at the state, not at the last action, is optimal for the process with sticky
actions.** Let $M$ be a Markov decision process with a finite set of states $S$, a finite nonempty
set of actions $A$, real rewards and stochastic transitions, and let $0 \le \gamma < 1$ and
$0 \le \zeta \le 1$. Then there is a map $\pi_0 : S \to A$ such that the policy
$(s, b) \mapsto \pi_0(s)$ has the optimal value of the process with sticky actions at every pair.
An optimal choice needs only the state.

Source: derived here. -/
theorem exists_policyValue_sticky_eq_optimalValue :
    ∃ π₀ : S → A, policyValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1
      (fun p ↦ π₀ p.1) = optimalValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 := by
  set q := stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1
  choose π₀ _ hπ₀ using fun s ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b ↦ q (s, b)
  exact ⟨π₀, policyValue_sticky_eq_optimalValue hM hγ0 hγ1 hζ0 hζ1 _ fun s _ ↦ (hπ₀ s).symm⟩

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and $0 \le \zeta < 1$, a policy
that at a pair $(s, b)$ chooses an action that is not of largest $q(s, \cdot)$ has a strictly
smaller value at $(s, b)$ than the optimal value.** Let $M$ be a Markov decision process with a
finite set of states $S$, a finite nonempty set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le
\gamma < 1$ and $0 \le \zeta < 1$, and let $q$ be the values of executed actions. Let $\pi$ be a
deterministic stationary policy of the process with sticky actions, $s$ a state and $b$ an action
with $q(s, \pi(s, b)) < \max_a q(s, a)$. Then the value of $\pi$ at $(s, b)$ is strictly smaller
than the optimal value at $(s, b)$.

Source: derived here. -/
theorem policyValue_sticky_lt (hζ : ζ < 1) (π : S × A → A) (s : S) (b : A)
    (h : stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1 (s, π (s, b)) <
      qMax (stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1) s) :
    policyValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 π (s, b) <
      optimalValue (sticky M ζ) γ (stochastic_sticky hM hζ0 hζ1) hγ0 hγ1 (s, b) := by
  have hS := stochastic_sticky hM hζ0 hζ1
  have hle := policyValue_le_optimalValue hS hγ0 hγ1 π
  have hfix := congrFun (policyBellman_policyValue hS hγ0 hγ1 π) (s, b)
  have hmono := policyBellman_mono hS hγ0 π hle (s, b)
  rw [hfix, optimalValue_sticky_eq hM hγ0 hγ1 hζ0 hζ1] at hmono
  simp only [policyBellman, qValue_sticky_of_fixed (stickyQBellman_stickyQ hM hγ0 hγ1 hζ0 hζ1)]
    at hmono
  rw [optimalValue_sticky hM hγ0 hγ1 hζ0 hζ1]
  have : 0 < 1 - ζ := by linarith
  nlinarith

omit hζ0 in
/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, $0 \le \gamma < 1$ and
$0 \le \zeta' \le \zeta \le 1$, the optimal value of the process with sticky actions for $\zeta$ is
at most that for $\zeta'$ at every pair.** Let $M$ be a Markov decision process with a finite set of
states, a finite nonempty set of actions, real rewards and transition probabilities that are
nonnegative and sum to $1$, let $0 \le \gamma < 1$ and $0 \le \zeta' \le \zeta \le 1$, and let
$V^*_\zeta$ and $V^*_{\zeta'}$ be the optimal values of the processes with sticky actions. Then
$V^*_\zeta(s, b) \le V^*_{\zeta'}(s, b)$ for every state $s$ and last action $b$: stickiness never
helps.

Source: derived here. -/
theorem optimalValue_sticky_le {ζ' : ℝ} (hζ'0 : 0 ≤ ζ') (hζ' : ζ' ≤ ζ) :
    optimalValue (sticky M ζ) γ (stochastic_sticky hM (hζ'0.trans hζ') hζ1) hγ0 hγ1 ≤
      optimalValue (sticky M ζ') γ (stochastic_sticky hM hζ'0 (hζ'.trans hζ1)) hγ0 hγ1 := by
  have hζ0 := hζ'0.trans hζ'
  have hS' := stochastic_sticky hM hζ'0 (hζ'.trans hζ1)
  have hq := stickyQBellman_stickyQ hM hγ0 hγ1 hζ0 hζ1
  rw [optimalValue_sticky_eq hM hγ0 hγ1 hζ0 hζ1]
  set q := stickyQ M γ ζ hM hγ0 hγ1 hζ0 hζ1
  set V : S × A → ℝ := fun p ↦ (1 - ζ) * qMax q p.1 + ζ * q p
  have hstep : V ≤ bellman (sticky M ζ') γ V := by
    rintro ⟨s, b⟩
    simp only [bellman, V, qValue_sticky_of_fixed hq]
    rw [sup'_affine q (by linarith) _ s]
    have : q (s, b) ≤ qMax q s := Finset.le_sup' (fun b ↦ q (s, b)) (Finset.mem_univ b)
    nlinarith
  have hle : ∀ n, V ≤ valueIteration (sticky M ζ') γ n V := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
        rw [valueIteration, Function.iterate_succ_apply']
        exact hstep.trans (bellman_mono hS' hγ0 ih)
  have ht := tendsto_valueIteration hS' hγ0 hγ1 V
  intro p
  exact ge_of_tendsto' ((continuous_apply p).continuousAt.tendsto.comp ht) fun n ↦ hle n p

omit hζ0 hζ1

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, and $0 \le \gamma < 1$, the optimal value of the
process with sticky actions for $\zeta = 0$ at a pair $(s, b)$ is the optimal value of the process
at $s$.** Let $M$ be a Markov decision process with a finite set of states, a finite nonempty set of
actions, real rewards and transition probabilities that are nonnegative and sum to $1$, and let
$0 \le \gamma < 1$. Then for every state $s$ and last action $b$, the optimal value at $(s, b)$ of
the process with sticky actions for $\zeta = 0$ is $V^*(s)$, the optimal value of $M$ at $s$.

Source: derived here. -/
theorem optimalValue_sticky_zero (s : S) (b : A) :
    optimalValue (sticky M 0) γ (stochastic_sticky hM le_rfl zero_le_one) hγ0 hγ1 (s, b) =
      optimalValue M γ hM hγ0 hγ1 s := by
  have h : bellman (sticky M 0) γ (fun p ↦ optimalValue M γ hM hγ0 hγ1 p.1) =
      fun p ↦ optimalValue M γ hM hγ0 hγ1 p.1 := by
    funext ⟨s, b⟩
    have := congrFun (bellman_optimalValue hM hγ0 hγ1) s
    simp only [bellman, qValue_sticky, sub_zero, one_mul, zero_mul, add_zero] at this ⊢
    exact this
  exact congrFun (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 h).symm (s, b)

/-- **For a Markov decision process with finitely many states and finitely many actions (at least
one), real rewards and stochastic transitions, and $0 \le \gamma < 1$, the optimal value of the
process with sticky actions for $\zeta = 1$ at a pair $(s, b)$ is the value at $s$ of choosing $b$
for ever.** Let $M$ be a Markov decision process with a finite set of states, a finite nonempty set
of actions, real rewards and transition probabilities that are nonnegative and sum to $1$, and let
$0 \le \gamma < 1$. Then for every state $s$ and last action $b$, the optimal value at $(s, b)$ of
the process with sticky actions for $\zeta = 1$ is the value at $s$ of the policy of $M$ that always
chooses $b$.

Source: derived here. -/
theorem optimalValue_sticky_one (s : S) (b : A) :
    optimalValue (sticky M 1) γ (stochastic_sticky hM zero_le_one le_rfl) hγ0 hγ1 (s, b) =
      policyValue M γ hM hγ0 hγ1 (fun _ ↦ b) s := by
  have h : bellman (sticky M 1) γ (fun p ↦ policyValue M γ hM hγ0 hγ1 (fun _ ↦ p.2) p.1) =
      fun p ↦ policyValue M γ hM hγ0 hγ1 (fun _ ↦ p.2) p.1 := by
    funext ⟨s, b⟩
    have := congrFun (policyBellman_policyValue hM hγ0 hγ1 fun _ ↦ b) s
    simp only [bellman, qValue_sticky, sub_self, zero_mul, one_mul, zero_add,
      Finset.sup'_const] at this ⊢
    exact this
  exact congrFun (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 h).symm (s, b)

omit hM hγ0 hγ1

/-! ### An example -/

/-- **A cycle of two states.** The Markov decision process with the states $0$ and $1$ and the
actions $x = 0$ and $y = 1$ in which every action leads from either state to the other; $x$ pays $1$
in the state $0$ and $-8$ in the state $1$, and $y$ pays $0$ in both.

Source: introduced here. -/
noncomputable def cycleMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := ![![1, 0], ![-8, 0]] s a
  prob s _ s' := if s' = s then 0 else 1

/-- **The cycle of two states has stochastic transitions.** Its transition values are $0$ or $1$,
and each row sums to $1$.

Source: derived here. -/
theorem stochastic_cycleMDP : cycleMDP.Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [cycleMDP]
    split_ifs <;> norm_num
  · fin_cases s <;> simp [cycleMDP, Fin.sum_univ_two]

omit [Fintype S] in
/-- With two actions the best value is the larger of two. -/
private theorem qMax_fin_two (q : S × Fin 2 → ℝ) (s : S) :
    qMax q s = max (q (s, 0)) (q (s, 1)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' (fun b ↦ q (s, b)) (Finset.mem_univ 0))
      (Finset.le_sup' (fun b ↦ q (s, b)) (Finset.mem_univ 1))

/-- **On the cycle of two states with $\gamma = 1/2$, the values of executed actions are
$(4/3, 1/3; -22/3, 2/3)$ for $\zeta = 0$ and $(-16/15, 0; -124/15, 0)$ for $\zeta = 1/2$.** On the
cycle of two states with the discount $\gamma = 1/2$, the values
$q(0, x), q(0, y); q(1, x), q(1, y)$ of executed actions are $4/3, 1/3; -22/3, 2/3$ for $\zeta = 0$
and $-16/15, 0; -124/15, 0$ for $\zeta = 1/2$. In the state $0$ the action $x$ has the larger value
for $\zeta = 0$ and the smaller one for $\zeta = 1/2$.

Source: derived here. -/
theorem stickyQ_cycleMDP :
    stickyQ cycleMDP (1 / 2) 0 stochastic_cycleMDP (by norm_num) (by norm_num) le_rfl
        zero_le_one = (fun p ↦ ![![4 / 3, 1 / 3], ![-22 / 3, 2 / 3]] p.1 p.2) ∧
      stickyQ cycleMDP (1 / 2) (1 / 2) stochastic_cycleMDP (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) = (fun p ↦ ![![-16 / 15, 0], ![-124 / 15, 0]] p.1 p.2) := by
  constructor
  · symm
    apply eq_stickyQ_of_stickyQBellman_eq
    funext ⟨s, a⟩
    fin_cases s <;> fin_cases a <;>
      simp [stickyQBellman, cycleMDP, qMax_fin_two, Fin.sum_univ_two, max_def] <;> norm_num
  · symm
    apply eq_stickyQ_of_stickyQBellman_eq
    funext ⟨s, a⟩
    fin_cases s <;> fin_cases a <;>
      simp [stickyQBellman, cycleMDP, qMax_fin_two, Fin.sum_univ_two, max_def] <;> norm_num

/-- **On the cycle of two states with $\gamma = 1/2$, choosing $x$ in the state $0$ and $y$ in the
state $1$ is optimal for $\zeta = 0$ and strictly worse at the pairs $(0, b)$ for $\zeta = 1/2$, and
choosing $y$ everywhere is optimal for $\zeta = 1/2$ and strictly worse at the pairs $(0, b)$ for
$\zeta = 0$.** On the cycle of two states, with the discount $\gamma = 1/2$ and every last action
$b$: the policy that chooses $x$ in the state $0$ and $y$ in the state $1$ has the optimal value at
every pair for $\zeta = 0$, and a value strictly below the optimal one at $(0, b)$ for
$\zeta = 1/2$; the policy that always chooses $y$ has the optimal value at every pair for
$\zeta = 1/2$, and a value strictly below the optimal one at $(0, b)$ for $\zeta = 0$. The action
$x$ pays $1$ now, but when it is repeated in the other state it costs $8$. So the best policy
changes with $\zeta$.

Source: derived here. -/
theorem cycleMDP_best_changes (h₀ : (sticky cycleMDP 0).Stochastic)
    (h₁ : (sticky cycleMDP (1 / 2)).Stochastic) (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1)
    (b : Fin 2) :
    policyValue (sticky cycleMDP 0) (1 / 2) h₀ hγ0 hγ1 (fun p ↦ if p.1 = 0 then 0 else 1) =
        optimalValue (sticky cycleMDP 0) (1 / 2) h₀ hγ0 hγ1 ∧
      policyValue (sticky cycleMDP (1 / 2)) (1 / 2) h₁ hγ0 hγ1
          (fun p ↦ if p.1 = 0 then 0 else 1) (0, b) <
        optimalValue (sticky cycleMDP (1 / 2)) (1 / 2) h₁ hγ0 hγ1 (0, b) ∧
      policyValue (sticky cycleMDP (1 / 2)) (1 / 2) h₁ hγ0 hγ1 (fun _ ↦ 1) =
        optimalValue (sticky cycleMDP (1 / 2)) (1 / 2) h₁ hγ0 hγ1 ∧
      policyValue (sticky cycleMDP 0) (1 / 2) h₀ hγ0 hγ1 (fun _ ↦ 1) (0, b) <
        optimalValue (sticky cycleMDP 0) (1 / 2) h₀ hγ0 hγ1 (0, b) := by
  obtain ⟨hq0, hq1⟩ := stickyQ_cycleMDP
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact policyValue_sticky_eq_optimalValue stochastic_cycleMDP hγ0 hγ1 le_rfl zero_le_one _
      fun s b ↦ by rw [hq0]; fin_cases s <;> simp [qMax_fin_two, max_def] <;> norm_num
  · exact policyValue_sticky_lt stochastic_cycleMDP hγ0 hγ1 (by norm_num) (by norm_num)
      (by norm_num) _ 0 b (by rw [hq1]; simp [qMax_fin_two, max_def]; norm_num)
  · exact policyValue_sticky_eq_optimalValue stochastic_cycleMDP hγ0 hγ1 (by norm_num)
      (by norm_num) _ fun s b ↦ by rw [hq1]; fin_cases s <;> simp [qMax_fin_two, max_def]
  · exact policyValue_sticky_lt stochastic_cycleMDP hγ0 hγ1 le_rfl zero_le_one zero_lt_one _ 0 b
      (by rw [hq0]; simp [qMax_fin_two, max_def]; norm_num)

/-! ### A fixed list of actions -/

/-- **Executed actions.** For a sequence $a_0, a_1, \dots$ of actions, where $a_0$ is the last
action before the list starts and $a_1, a_2, \dots$ are the chosen ones, and coins $c_0, c_1, \dots$
in $\{\mathrm{true}, \mathrm{false}\}$, the executed actions are $e_0 = a_0$ and $e_{t+1} = e_t$ if
$c_t$ is true (the last executed action is repeated) and $e_{t+1} = a_{t+1}$ otherwise.

Source: the rule of repeating the previously executed action is from M. C. Machado, M. G. Bellemare,
E. Talvitie, J. Veness, M. Hausknecht and M. Bowling, *Revisiting the Arcade Learning Environment:
Evaluation Protocols and Open Problems for General Agents*, Journal of Artificial Intelligence
Research 61 (2018), 523–562, Section 5.2 (not read; unverified). Introduced here as a recursion on a
given sequence of coins. -/
def executed (a : ℕ → A) (c : ℕ → Bool) : ℕ → A
  | 0 => a 0
  | t + 1 => if c t then executed a c t else a (t + 1)

omit [Fintype A] [Nonempty A] in
/-- **If the coins are independent and each repeats the last executed action with probability
$\zeta$, $0 \le \zeta \le 1$, then for every $n$ a fixed list of chosen actions $a_1, \dots, a_n$ is
executed exactly with probability $(1 - \zeta)^c$, where $c$ is the number of $t < n$ with
$a_{t+1} \ne a_t$ and $a_0$ is the last action before the list starts.** Let $0 \le \zeta \le 1$,
let the coins $c_0, c_1, \dots$ be independent, each true with probability $\zeta$, let
$a_0, a_1, \dots$ be actions and $n \in \mathbb{N}$. Then the probability that the executed actions
satisfy $e_{t+1} = a_{t+1}$ for every $t < n$ is $(1 - \zeta)^c$, where $c$ is the number of $t < n$
with $a_{t+1} \ne a_t$. Only the changes count, not the length.

Source: derived here. -/
theorem measureReal_executed_eq {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (a : ℕ → A) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨ζ, hζ0, hζ1⟩).real
        {c | ∀ t < n, executed a c (t + 1) = a (t + 1)} =
      (1 - ζ) ^ ((Finset.range n).filter fun t ↦ a (t + 1) ≠ a t).card := by
  have hset : {c : ℕ → Bool | ∀ t < n, executed a c (t + 1) = a (t + 1)} =
      Set.pi ↑((Finset.range n).filter fun t ↦ a (t + 1) ≠ a t) (fun _ ↦ {false}) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_singleton_iff]
    constructor
    · intro h t ⟨ht, hne⟩
      have key : ∀ t ≤ n, executed a c t = a t := by
        intro t
        cases t with
        | zero => intro _; rfl
        | succ t => intro ht; exact h t (by omega)
      have h1 := h t ht
      change (if c t then executed a c t else a (t + 1)) = a (t + 1) at h1
      rw [key t ht.le] at h1
      cases hc : c t
      · rfl
      · simp only [hc, ite_true] at h1
        exact absurd h1.symm hne
    · intro h
      have key : ∀ t ≤ n, executed a c t = a t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
            intro ht
            change (if c t then executed a c t else a (t + 1)) = a (t + 1)
            rw [ih (by omega)]
            by_cases heq : a (t + 1) = a t
            · split_ifs <;> simp [heq]
            · rw [h t ⟨by omega, heq⟩]
              simp
      exact fun t ht ↦ key (t + 1) ht
  have hb : (bernoulliMeasure true false (⟨ζ, hζ0, hζ1⟩ : unitInterval) {false}).toReal =
      1 - ζ := by
    rw [← measureReal_def]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl
  rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod]
  simp only [hb, Finset.prod_const]

end Cslib.Algorithms.Lean.MarkovDecision.StickyActions
