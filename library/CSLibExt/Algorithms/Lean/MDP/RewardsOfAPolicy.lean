/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# All the rewards that make a given policy optimal

An expert is watched, and one asks which reward explains what it does. In a finite Markov decision
process with discount $0 \le \gamma < 1$, with exact knowledge of the policy and of the transitions,
the rewards that make a policy $\pi$ optimal, among the policies that are maps from states to
actions, are described exactly.

* **All the rewards.** A reward makes $\pi$ optimal exactly when it is $r(s, a) = V(s) - \gamma
  \sum_{s'} P(s' \mid s, a) V(s') - \lambda(s, a)$ for a function $V$ of the state and a penalty
  $\lambda \ge 0$ that is $0$ on the actions of $\pi$; then $V$ is the optimal value and $\lambda(s,
  a) = V^*(s) - Q^*(s, a)$ is the loss of the action $a$. The first part is a potential-based term.
  When there is at least one state, the behaviour of an optimal expert alone does not select a
  unique reward.
* **Only one optimal policy.** $\pi$ is the only optimal policy exactly when every other action has
  a positive penalty. The reward $1$ for doing as $\pi$ makes $\pi$ the only optimal policy, and the
  reward $0$ makes every policy optimal.
* **A cone.** Sums and nonnegative multiples of rewards that make $\pi$ optimal make it optimal.
* **Another world.** For $0 < \gamma < 1$, two rewards can make the same policy optimal in one world
  and opposite policies optimal in another world with the same states and actions.

## Statements

* `isOptimalFor_iff`: all the rewards, and the uniqueness of the decomposition.
* `isOptimalFor_unique_iff`: when the policy is the only optimal one.
* `isOptimalFor_indicator`: the reward for doing as the policy, and the reward $0$.
* `isOptimalFor_cone`: sums and nonnegative multiples.
* `rewards_in_another_world`: an example with two worlds.

## Proof

For a decomposed reward the action values against $V$ are $V(s) - \lambda(s, a)$, at most $V(s)$ and
equal to it on the actions of $\pi$; so $V$ solves the Bellman optimality equation and the Bellman
equation of $\pi$, and is both the optimal value and the value of $\pi$. Conversely the optimal
value and the losses of the actions give a decomposition. A policy is optimal for a decomposed
reward exactly when the penalty vanishes along it, which gives the uniqueness criterion.

## References

* A. Y. Ng and S. Russell, *Algorithms for Inverse Reinforcement Learning*, ICML 2000, Section 3.1,
  Theorem 3 and the Remark after it (not read; unverified): for a policy that plays the action $a_1$
  in every state, rewards $R$ of the state only and $0 < \gamma < 1$, optimality is $(P_{a_1} -
  P_a)(I - \gamma P_{a_1})^{-1} R \ge 0$, componentwise, for every action $a$. The strict version
  for a unique optimal policy requires strict inequalities only for $a \ne a_1$; for $a=a_1$ the
  expression is zero. The reward $0$, and any constant reward, makes every policy optimal.
* A. Y. Ng, D. Harada and S. Russell, *Policy invariance under reward transformations: theory and
  application to reward shaping*, ICML 1999 (not read; unverified): adding a potential-based term to
  the reward does not change the optimal policies.
* A. M. Metelli, G. Ramponi, A. Concetti and M. Restelli, *Provably Efficient Learning of
  Transferable Rewards*, ICML 2021 (not read; unverified): the rewards of the state and the action
  that make an expert's policy optimal, as a potential-based term minus a nonnegative penalty that
  vanishes on the expert's actions.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardsOfAPolicy

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **A Markov decision process with another reward.** For process data with states $S$, actions $A$
and real transition entries $P(s,a,s')$, replace the reward by $r : S \times A \to \mathbb{R}$ and
leave all transition entries unchanged. No stochasticity condition is needed for this replacement.
It is the process `OptimalPolicySets.withReward`.

Source: introduced here as notation. -/
abbrev withReward (M : MDP S A ℝ) (r : S → A → ℝ) : MDP S A ℝ := OptimalPolicySets.withReward M r

/-- **A policy optimal for a reward.** Let a Markov decision process have finitely many states, a
finite nonempty set of actions and transition probabilities $P(s, a, s')$, nonnegative and of sum
$1$ over $s'$, and let $0 \le \gamma < 1$. A map $\pi$ from states to actions is optimal for a
reward $r(s, a)$ if its value for $r$, the solution of $V(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s,
\pi(s), s') V(s')$, equals the optimal value for $r$ in every state.

Source: introduced here as notation. -/
def IsOptimalFor (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → A → ℝ) (π : S → A) : Prop :=
  policyValue (withReward M r) γ hM hγ0 hγ1 π = optimalValue (withReward M r) γ hM hγ0 hγ1

variable {M : MDP S A ℝ} {γ : ℝ}

/-! ### Decompositions -/

omit [Fintype A] [Nonempty A] in
-- The action values of a decomposed reward are `V - l`.
private theorem qValue_of_decomposition {r : S → A → ℝ} {V : S → ℝ} {l : S → A → ℝ}
    (hr : ∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) (s : S) (a : A) :
    qValue (withReward M r) γ V s a = V s - l s a := by
  simp only [qValue, OptimalPolicySets.withReward, hr]
  ring

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- A decomposition makes `V` the optimal value and the value of `π`.
private theorem eq_of_decomposition {r : S → A → ℝ} {π : S → A} {V : S → ℝ} {l : S → A → ℝ}
    (hl0 : ∀ s a, 0 ≤ l s a) (hlπ : ∀ s, l s (π s) = 0)
    (hr : ∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) :
    V = optimalValue (withReward M r) γ hM hγ0 hγ1 ∧
      V = policyValue (withReward M r) γ hM hγ0 hγ1 π := by
  refine ⟨eq_optimalValue_of_bellman_eq (M := withReward M r) hM hγ0 hγ1 (funext fun s ↦ ?_),
    eq_policyValue_of_policyBellman_eq (M := withReward M r) hM hγ0 hγ1 π (funext fun s ↦ ?_)⟩
  · refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · rw [qValue_of_decomposition hr]
      linarith [hl0 s a]
    · refine le_trans ?_ (Finset.le_sup' (qValue (withReward M r) γ V s) (mem_univ (π s)))
      rw [qValue_of_decomposition hr, hlπ s, sub_zero]
  · change qValue (withReward M r) γ V s (π s) = V s
    rw [qValue_of_decomposition hr, hlπ s, sub_zero]

-- A policy is optimal for a decomposed reward exactly when the penalty vanishes along it.
private theorem isOptimalFor_iff_penalty {r : S → A → ℝ} {π : S → A} {V : S → ℝ}
    {l : S → A → ℝ} (hl0 : ∀ s a, 0 ≤ l s a) (hlπ : ∀ s, l s (π s) = 0)
    (hr : ∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) (π' : S → A) :
    IsOptimalFor M γ hM hγ0 hγ1 r π' ↔ ∀ s, l s (π' s) = 0 := by
  obtain ⟨hV, -⟩ := eq_of_decomposition hM hγ0 hγ1 hl0 hlπ hr
  constructor
  · intro h s
    have hfix := policyBellman_policyValue (M := withReward M r) hM hγ0 hγ1 π'
    rw [h, ← hV] at hfix
    have := congrFun hfix s
    change qValue (withReward M r) γ V s (π' s) = V s at this
    rw [qValue_of_decomposition hr] at this
    linarith
  · intro h
    unfold IsOptimalFor
    rw [← (eq_of_decomposition hM hγ0 hγ1 hl0 h hr).2, ← hV]

/-! ### The theorems -/

/-- **In a finite Markov decision process with $0 \le \gamma < 1$, the rewards making a
deterministic stationary policy optimal are exactly $V(s) - \gamma \sum_{s'} P(s' \mid s,a)V(s')$
minus a nonnegative penalty vanishing on the policy's actions, with unique state function $V$ and
penalty.** Let $S$ be a finite set of states, $A$ a finite nonempty set of actions, $P(s' \mid s,
a)$ transition probabilities, nonnegative and summing to $1$ over $s'$, and $0 \le \gamma < 1$ a
discount. A policy is a map $\pi$ from states to actions, deterministic and stationary. For a reward
$r(s, a)$, the value of $\pi$ is the solution of $V(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s' \mid
s, \pi(s)) V(s')$, the optimal value $V^*$ is the solution of $V^*(s) = \max_a Q^*(s, a)$ with
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^*(s')$, and $\pi$ is optimal for $r$ when
its value equals the optimal value in every state. For a policy $\pi$ and a reward $r$:

1. $\pi$ is optimal for $r$ exactly when there are a function $V$ on the states and a penalty
   $\lambda(s, a) \ge 0$ with $\lambda(s, \pi(s)) = 0$ for every state $s$ and
   $r(s, a) = V(s) - \gamma \sum_{s'} P(s' \mid s, a) V(s') - \lambda(s, a)$ for all $s$ and $a$;
2. for every such pair, $V$ is the optimal value $V^*$ and $\lambda(s, a) = V^*(s) - Q^*(s, a)$ is
   the loss of the action $a$ in the state $s$.

Source: for rewards $R$ of the state only and $0 < \gamma < 1$, A. Y. Ng and S. Russell, *Algorithms
for Inverse Reinforcement Learning*, ICML 2000, Section 3.1, Theorem 3 (not read; unverified),
characterize the optimality of a policy that plays the action $a_1$ in every state by $(P_{a_1} -
P_a)(I - \gamma P_{a_1})^{-1} R \ge 0$, componentwise, for every action $a$. The characterization of
item 1 for rewards of the state and the action, a potential-based term minus a nonnegative penalty
vanishing on the expert's actions, is known: A. M. Metelli, G. Ramponi, A. Concetti and M. Restelli,
*Provably Efficient Learning of Transferable Rewards*, ICML 2021 (not read; unverified). Sufficiency
also follows from potential-based shaping in A. Y. Ng, D. Harada and S. Russell, *Policy invariance
under reward transformations: theory and application to reward shaping*, ICML 1999 (not read;
unverified), since $\pi$ is optimal for $-\lambda$. Derived here: item 2, which identifies the state
function with the optimal value and the penalty with the action loss, with its proof. -/
theorem isOptimalFor_iff (r : S → A → ℝ) (π : S → A) :
    (IsOptimalFor M γ hM hγ0 hγ1 r π ↔ ∃ (V : S → ℝ) (l : S → A → ℝ), (∀ s a, 0 ≤ l s a) ∧
      (∀ s, l s (π s) = 0) ∧ ∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) ∧
    ∀ (V : S → ℝ) (l : S → A → ℝ), (∀ s a, 0 ≤ l s a) → (∀ s, l s (π s) = 0) →
      (∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) →
      V = optimalValue (withReward M r) γ hM hγ0 hγ1 ∧
      ∀ s a, l s a = optimalValue (withReward M r) γ hM hγ0 hγ1 s -
        qValue (withReward M r) γ (optimalValue (withReward M r) γ hM hγ0 hγ1) s a := by
  set W := optimalValue (withReward M r) γ hM hγ0 hγ1 with hW
  have huniq : ∀ (V : S → ℝ) (l : S → A → ℝ), (∀ s a, 0 ≤ l s a) → (∀ s, l s (π s) = 0) →
      (∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) →
      V = W ∧ ∀ s a, l s a = W s - qValue (withReward M r) γ W s a := by
    intro V l hl0 hlπ hr
    obtain ⟨hV, -⟩ := eq_of_decomposition hM hγ0 hγ1 hl0 hlπ hr
    rw [← hW] at hV
    refine ⟨hV, fun s a ↦ ?_⟩
    rw [← hV, qValue_of_decomposition hr]
    ring
  refine ⟨⟨fun h ↦ ?_, fun ⟨V, l, hl0, hlπ, hr⟩ ↦ ?_⟩, huniq⟩
  · refine ⟨W, fun s a ↦ W s - qValue (withReward M r) γ W s a, fun s a ↦ ?_, fun s ↦ ?_,
      fun s a ↦ ?_⟩
    · have hb := congrFun (bellman_optimalValue (M := withReward M r) hM hγ0 hγ1) s
      rw [← hW] at hb
      have := Finset.le_sup' (qValue (withReward M r) γ W s) (mem_univ a)
      change qValue (withReward M r) γ W s a ≤ bellman (withReward M r) γ W s at this
      linarith
    · have hfix := congrFun (policyBellman_policyValue (M := withReward M r) hM hγ0 hγ1 π) s
      unfold IsOptimalFor at h
      rw [h, ← hW] at hfix
      change qValue (withReward M r) γ W s (π s) = W s at hfix
      linarith
    · simp only [qValue, OptimalPolicySets.withReward]
      ring
  · unfold IsOptimalFor
    obtain ⟨hV1, hV2⟩ := eq_of_decomposition hM hγ0 hγ1 hl0 hlπ hr
    rw [← hV1, ← hV2]

/-- **In a finite Markov decision process with $0 \le \gamma < 1$ and reward $V(s) - \gamma
\sum_{s'} P(s' \mid s,a)V(s') - \lambda(s,a)$, if $\lambda$ is nonnegative and vanishes on a
deterministic stationary policy's actions, that policy is the only optimal deterministic stationary
policy exactly when every other action has positive penalty.** Let $S$ be a finite set of states,
$A$ a finite nonempty set of actions, $P(s' \mid s, a)$ transition probabilities, nonnegative and
summing to $1$ over $s'$, and $0 \le \gamma < 1$ a discount. A policy is a map $\pi$ from states to
actions, deterministic and stationary. For a reward $r(s, a)$, the value of $\pi$ is the solution of
$V(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s' \mid s, \pi(s)) V(s')$, the optimal value $V^*$ is the
solution of $V^*(s) = \max_a Q^*(s, a)$ with $Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)
V^*(s')$, and $\pi$ is optimal for $r$ when its value equals the optimal value in every state. Let
$\pi$ be a policy and $r(s, a) = V(s) - \gamma \sum_{s'} P(s' \mid s, a) V(s') - \lambda(s, a)$ a
reward with a penalty $\lambda \ge 0$ that is $0$ on the actions of $\pi$. Then $\pi$ is the only
policy optimal for $r$ exactly when $\lambda(s, a) > 0$ for every state $s$ and every action $a \ne
\pi(s)$.

Source: for rewards of the state only and $0 < \gamma < 1$, the strict version of the inequalities
of Theorem 3, in the Remark after it, gives the condition for a unique optimal policy: A. Y. Ng and
S. Russell, *Algorithms for Inverse Reinforcement Learning*, ICML 2000, Section 3.1 (not read;
unverified). Derived here: the formulation for rewards of the state and the action in terms of
penalties, including $\gamma = 0$, with its proof. -/
theorem isOptimalFor_unique_iff (r : S → A → ℝ) (π : S → A) (V : S → ℝ) (l : S → A → ℝ)
    (hl0 : ∀ s a, 0 ≤ l s a) (hlπ : ∀ s, l s (π s) = 0)
    (hr : ∀ s a, r s a = V s - γ * ∑ s', M.prob s a s' * V s' - l s a) :
    (∀ π', IsOptimalFor M γ hM hγ0 hγ1 r π' → π' = π) ↔ ∀ s a, a ≠ π s → 0 < l s a := by
  classical
  constructor
  · intro h s a ha
    refine lt_of_le_of_ne (hl0 s a) fun h0 ↦ ha ?_
    have hopt : IsOptimalFor M γ hM hγ0 hγ1 r (Function.update π s a) := by
      refine (isOptimalFor_iff_penalty hM hγ0 hγ1 hl0 hlπ hr _).2 fun s' ↦ ?_
      by_cases hs : s' = s
      · subst hs
        rw [Function.update_self]
        exact h0.symm
      · rw [Function.update_of_ne hs]
        exact hlπ s'
    have := congrFun (h _ hopt) s
    rwa [Function.update_self] at this
  · intro h π' hπ'
    funext s
    by_contra hne
    have := (isOptimalFor_iff_penalty hM hγ0 hγ1 hl0 hlπ hr π').1 hπ' s
    linarith [h s (π' s) hne]

/-- **For $0 \le \gamma < 1$, the reward $1$ for doing as a given policy, and $0$ otherwise, makes
it the only optimal policy, and the reward $0$ makes every policy optimal.** Let $S$ be a finite set
of states, $A$ a finite nonempty set of actions, $P(s' \mid s, a)$ transition probabilities,
nonnegative and summing to $1$ over $s'$, and $0 \le \gamma < 1$ a discount. A policy is a map $\pi$
from states to actions, deterministic and stationary. For a reward $r(s, a)$, the value of $\pi$ is
the solution of $V(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s' \mid s, \pi(s)) V(s')$, the optimal
value $V^*$ is the solution of $V^*(s) = \max_a Q^*(s, a)$ with $Q^*(s, a) = r(s, a) + \gamma
\sum_{s'} P(s' \mid s, a) V^*(s')$, and $\pi$ is optimal for $r$ when its value equals the optimal
value in every state. Let $\pi$ be a policy. Then:

1. for the reward $r(s, a) = 1$ when $a = \pi(s)$ and $0$ otherwise, a policy is optimal exactly
   when it is $\pi$;
2. for the reward $0$, every policy is optimal.

Source: item 2 is known: A. Y. Ng and S. Russell, *Algorithms for Inverse Reinforcement Learning*,
ICML 2000, Section 3.1, after the Remark to Theorem 3 (not read; unverified), note that the reward
$0$, and indeed any constant reward, makes every policy optimal. Derived here: item 1, with its
proof. -/
theorem isOptimalFor_indicator [DecidableEq A] (π : S → A) :
    (∀ π', IsOptimalFor M γ hM hγ0 hγ1 (fun s a ↦ if a = π s then 1 else 0) π' ↔ π' = π) ∧
    ∀ π', IsOptimalFor M γ hM hγ0 hγ1 0 π' := by
  have hγ : (1 - γ) ≠ 0 := by linarith
  have hsum : ∀ s a, ∑ s', M.prob s a s' * (1 / (1 - γ)) = 1 / (1 - γ) := fun s a ↦ by
    rw [← Finset.sum_mul, hM.2 s a, one_mul]
  -- the decomposition of the indicator
  have hr : ∀ s a, (if a = π s then (1 : ℝ) else 0) =
      1 / (1 - γ) - γ * ∑ s', M.prob s a s' * (1 / (1 - γ)) - (if a = π s then 0 else 1) := by
    intro s a
    rw [hsum]
    field_simp
    split_ifs <;> ring
  have hl0 : ∀ s a, (0 : ℝ) ≤ if a = π s then 0 else 1 := fun s a ↦ by split_ifs <;> norm_num
  have hlπ : ∀ s, (if π s = π s then (0 : ℝ) else 1) = 0 := fun s ↦ by simp
  refine ⟨fun π' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun π' ↦ ?_⟩
  · refine (isOptimalFor_unique_iff hM hγ0 hγ1 _ π (fun _ ↦ 1 / (1 - γ)) _ hl0 hlπ hr).2
      (fun s a ha ↦ ?_) π' h
    simp [ha]
  · subst h
    exact ((isOptimalFor_iff hM hγ0 hγ1 _ π').1.2 ⟨_, _, hl0, hlπ, hr⟩)
  · refine (isOptimalFor_iff hM hγ0 hγ1 _ π').1.2 ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ le_rfl,
      fun _ ↦ rfl, fun s a ↦ ?_⟩
    simp

/-- **For $0 \le \gamma < 1$, sums and nonnegative multiples of rewards that make a policy optimal
make it optimal.** Let $S$ be a finite set of states, $A$ a finite nonempty set of actions, $P(s'
\mid s, a)$ transition probabilities, nonnegative and summing to $1$ over $s'$, and $0 \le \gamma <
1$ a discount. A policy is a map $\pi$ from states to actions, deterministic and stationary. For a
reward $r(s, a)$, the value of $\pi$ is the solution of $V(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s'
\mid s, \pi(s)) V(s')$, the optimal value $V^*$ is the solution of $V^*(s) = \max_a Q^*(s, a)$ with
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) V^*(s')$, and $\pi$ is optimal for $r$ when
its value equals the optimal value in every state. Let $\pi$ be a policy. Then:

1. if $\pi$ is optimal for the rewards $r_1$ and $r_2$, it is optimal for $r_1 + r_2$;
2. if $\pi$ is optimal for $r$ and $c \ge 0$, it is optimal for $c\, r$.

Source: for rewards of the state only and $0 < \gamma < 1$, closure under sums and nonnegative
multiples follows from the homogeneous inequalities of A. Y. Ng and S. Russell, *Algorithms for
Inverse Reinforcement Learning*, ICML 2000, Section 3.1, Theorem 3 (not read; unverified). Positive
scaling preserves optimal policies: A. Y. Ng, D. Harada and S. Russell, *Policy invariance under
reward transformations: theory and application to reward shaping*, ICML 1999 (not read; unverified).
At scale zero every policy is optimal. Derived here: closure under addition for rewards of the state
and the action, with its proof. -/
theorem isOptimalFor_cone (π : S → A) :
    (∀ r₁ r₂ : S → A → ℝ, IsOptimalFor M γ hM hγ0 hγ1 r₁ π → IsOptimalFor M γ hM hγ0 hγ1 r₂ π →
      IsOptimalFor M γ hM hγ0 hγ1 (r₁ + r₂) π) ∧
    ∀ (c : ℝ) (r : S → A → ℝ), 0 ≤ c → IsOptimalFor M γ hM hγ0 hγ1 r π →
      IsOptimalFor M γ hM hγ0 hγ1 (c • r) π := by
  refine ⟨fun r₁ r₂ h₁ h₂ ↦ ?_, fun c r hc h ↦ ?_⟩
  · obtain ⟨V₁, l₁, h0₁, hπ₁, hr₁⟩ := (isOptimalFor_iff hM hγ0 hγ1 r₁ π).1.1 h₁
    obtain ⟨V₂, l₂, h0₂, hπ₂, hr₂⟩ := (isOptimalFor_iff hM hγ0 hγ1 r₂ π).1.1 h₂
    refine (isOptimalFor_iff hM hγ0 hγ1 _ π).1.2 ⟨V₁ + V₂, l₁ + l₂,
      fun s a ↦ add_nonneg (h0₁ s a) (h0₂ s a), fun s ↦ by simp [hπ₁ s, hπ₂ s], fun s a ↦ ?_⟩
    simp only [Pi.add_apply, hr₁, hr₂, mul_add, Finset.sum_add_distrib]
    ring
  · obtain ⟨V, l, h0, hπ, hr⟩ := (isOptimalFor_iff hM hγ0 hγ1 r π).1.1 h
    refine (isOptimalFor_iff hM hγ0 hγ1 _ π).1.2 ⟨c • V, c • l,
      fun s a ↦ mul_nonneg hc (h0 s a), fun s ↦ by simp [hπ s], fun s a ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hr]
    have : ∑ s', M.prob s a s' * (c * V s') = c * ∑ s', M.prob s a s' * V s' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]
    ring

/-! ### Two worlds -/

/-- **The first world of the example.** Two states $0$ and $1$ and two actions, true and false. From
every state, the action true leads to the state $1$ and the action false to the state $0$, with
probability $1$; the reward is $0$.

Source: introduced here. -/
def worldOne : MDP (Fin 2) Bool ℝ where
  reward _ _ := 0
  prob _ x s' := if s' = (if x then 1 else 0) then 1 else 0

/-- **The second world of the example.** Two states $0$ and $1$ and two actions, true and false.
From every state, the action true leads to the state $0$ and the action false to the state $1$, with
probability $1$; the reward is $0$.

Source: introduced here. -/
def worldTwo : MDP (Fin 2) Bool ℝ where
  reward _ _ := 0
  prob _ x s' := if s' = (if x then 0 else 1) then 1 else 0

/-- **The transitions of the first world are probabilities.** In the first world of the example, the
transition probabilities are nonnegative and of sum $1$ over the next state.

Source: derived here. -/
theorem worldOne_stochastic : worldOne.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [worldOne]; split_ifs <;> norm_num,
    fun _ x ↦ by cases x <;> simp [worldOne]⟩

/-- **The transitions of the second world are probabilities.** In the second world of the example,
the transition probabilities are nonnegative and of sum $1$ over the next state.

Source: derived here. -/
theorem worldTwo_stochastic : worldTwo.Stochastic :=
  ⟨fun _ _ _ ↦ by simp only [worldTwo]; split_ifs <;> norm_num,
    fun _ x ↦ by cases x <;> simp [worldTwo]⟩

/-- **The first reward of the example.** For a real number $\gamma$, two states $0$ and $1$ and two
actions true and false, $r_1(s, x) = 1_{s = 1} - \gamma\, 1_{x = \text{true}}$.

Source: introduced here. -/
def rewardOne (γ : ℝ) : Fin 2 → Bool → ℝ :=
  fun s x ↦ (if s = 1 then 1 else 0) - (if x then γ else 0)

/-- **The second reward of the example.** For two states and two actions true and false, $r_2(s,
x) = 1$ when $x$ is true and $0$ otherwise.

Source: introduced here. -/
def rewardTwo : Fin 2 → Bool → ℝ := fun _ x ↦ if x = true then 1 else 0

/-- **For $0 < \gamma < 1$, two rewards can make the same policy optimal in one world with two
states and two actions, and opposite policies optimal in another world with the same states and
actions.** Consider two states $0$ and $1$, two actions $a$ and $b$, and a discount $0 < \gamma <
1$. A policy is a map from states to actions, deterministic and stationary, and it is optimal for a
reward when its value equals the optimal value in every state. In the first world the action $a$
leads to the state $1$ and the action $b$ to the state $0$, from every state; in the second world
$a$ leads to $0$ and $b$ to $1$. Let $r_1(s, a) = 1_{s = 1} - \gamma$ and $r_1(s, b) = 1_{s = 1}$,
and let $r_2(s, x) = 1$ when $x = a$ and $0$ otherwise. Then:

1. in the first world every policy is optimal for $r_1$, in particular always playing $a$;
2. in the first world always playing $a$ is optimal for $r_2$;
3. in the second world a policy is optimal for $r_1$ exactly when it always plays $b$;
4. in the second world, from the state $0$, always playing $a$ loses $2 \gamma / (1 - \gamma)$
   against the optimal value for $r_1$;
5. in the second world a policy is optimal for $r_2$ exactly when it always plays $a$.

Source: derived here. -/
theorem rewards_in_another_world {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ π, IsOptimalFor worldOne γ worldOne_stochastic hγ0.le hγ1 (rewardOne γ) π) ∧
    IsOptimalFor worldOne γ worldOne_stochastic hγ0.le hγ1 rewardTwo (fun _ ↦ true) ∧
    (∀ π, IsOptimalFor worldTwo γ worldTwo_stochastic hγ0.le hγ1 (rewardOne γ) π ↔
      π = fun _ ↦ false) ∧
    optimalValue (withReward worldTwo (rewardOne γ)) γ worldTwo_stochastic hγ0.le hγ1 0 -
      policyValue (withReward worldTwo (rewardOne γ)) γ worldTwo_stochastic hγ0.le hγ1
        (fun _ ↦ true) 0 = 2 * γ / (1 - γ) ∧
    (∀ π, IsOptimalFor worldTwo γ worldTwo_stochastic hγ0.le hγ1 rewardTwo π ↔
      π = fun _ ↦ true) := by
  have hγ : (1 : ℝ) - γ ≠ 0 := by linarith
  -- the second world: the decomposition of the first reward
  set V : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 / (1 - γ) else γ / (1 - γ) with hV
  set l : Fin 2 → Bool → ℝ := fun _ x ↦ if x then 2 * γ else 0 with hl
  have hl0 : ∀ s x, 0 ≤ l s x := fun s x ↦ by
    simp only [hl]
    split_ifs <;> linarith
  have hlπ : ∀ s, l s ((fun _ ↦ false) s) = 0 := fun s ↦ by simp [hl]
  have hr : ∀ s x, rewardOne γ s x = V s - γ * ∑ s', worldTwo.prob s x s' * V s' - l s x := by
    intro s x
    fin_cases s <;> cases x <;> simp [rewardOne, worldTwo, hV, hl, Fin.sum_univ_two] <;>
      field_simp <;> ring
  refine ⟨fun π ↦ ?_, ?_, fun π ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_, fun π ↦ ?_⟩
  · -- the first world: the first reward is `V - γ P V` with `V = 1[s = 1]`
    refine (isOptimalFor_iff worldOne_stochastic hγ0.le hγ1 _ π).1.2
      ⟨fun s ↦ if s = 1 then 1 else 0, fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl,
        fun s x ↦ ?_⟩
    fin_cases s <;> cases x <;> simp [rewardOne, worldOne]
  · exact ((isOptimalFor_indicator worldOne_stochastic hγ0.le hγ1 (fun _ ↦ true)).1 _).2 rfl
  · refine (isOptimalFor_unique_iff worldTwo_stochastic hγ0.le hγ1 _ (fun _ ↦ false) V l hl0 hlπ
      hr).2 (fun s x hx ↦ ?_) π h
    have : x = true := by simpa using hx
    simp only [hl, this, ↓reduceIte]
    linarith
  · subst h
    exact (isOptimalFor_iff worldTwo_stochastic hγ0.le hγ1 _ _).1.2 ⟨V, l, hl0, hlπ, hr⟩
  · have hopt := ((isOptimalFor_iff worldTwo_stochastic hγ0.le hγ1 _ (fun _ ↦ false)).2 V l hl0
      hlπ hr).1
    -- the value of always taking the action `true`
    set W : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 - γ - γ ^ 2 / (1 - γ) else -γ / (1 - γ)
      with hW
    have hWval : W = policyValue (withReward worldTwo (rewardOne γ)) γ worldTwo_stochastic
        hγ0.le hγ1 (fun _ ↦ true) := by
      refine eq_policyValue_of_policyBellman_eq (M := withReward worldTwo (rewardOne γ))
        worldTwo_stochastic hγ0.le hγ1 _ (funext fun s ↦ ?_)
      fin_cases s <;> simp [policyBellman, qValue, OptimalPolicySets.withReward, worldTwo,
        rewardOne, hW, Fin.sum_univ_two] <;> field_simp <;> ring
    rw [← hopt, ← hWval]
    simp only [hV, hW]
    norm_num
    field_simp
    ring
  · exact (isOptimalFor_indicator worldTwo_stochastic hγ0.le hγ1 (fun _ ↦ true)).1 π

end Cslib.Algorithms.Lean.MarkovDecision.RewardsOfAPolicy
