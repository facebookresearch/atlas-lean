/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Data.Set.Card

/-!
# Which sets of policies a reward can make optimal

One wants an agent to behave in one of several acceptable ways, and writes a reward for it. Which
sets of deterministic stationary policies are exactly the policies optimal at every state for some
reward? For instance, can a reward ask for the same action in every state? Here a finite discounted
Markov decision process has a finite set $S$ of states, a finite nonempty set $A$ of actions,
transition probabilities $P(s, a, s')$ and a discount $0 \le \gamma < 1$; the transitions and the
discount are given and only the reward $r(s, a)$ is chosen. A box is a set $\prod_s A_s$ of
policies, one nonempty set $A_s$ of actions for each state.

* `withReward`: the process with the same transitions and a new reward.
* `optimalPolicies`: the deterministic stationary policies optimal at every state.
* `IsMixClosed`: closure under mixing state by state.
* `optimal_policies_box`: the deterministic stationary policies optimal at every state form a box,
  the policies that choose in every state an action maximizing the optimal action value.
* `every_box`: every box with nonempty sides is the set of deterministic stationary policies optimal
  at every state for the reward $0$ on its actions and $-1$ elsewhere, whatever the transitions and
  the discount.
* `expressible_iff`: a set of deterministic stationary policies is the set of policies optimal at
  every state for some reward exactly when it is nonempty and closed under mixing state by state.
* `constant_policies`: with at least two states and two actions, no reward makes the constant
  policies exactly the deterministic stationary policies optimal at every state.
* `action_free_transitions`: when the transitions do not depend on the action,
  $V^{aa} + V^{bb} = V^{ab} + V^{ba}$ for two states and two actions, and in general the values of
  two deterministic stationary policies add up to those of their two mixtures, so no reward makes
  both strictly better than both mixtures at a state.
* `count_expressible`: exactly $(2^{|A|} - 1)^{|S|}$ sets of deterministic stationary policies are
  the set of policies optimal at every state for some reward.

**Reading.** A reward on states and actions can say in each state which actions are good, but not
that the choices in different states must fit together. Of the $2^{|A|^{|S|}} - 1$ nonempty sets of
deterministic stationary policies, $(2^{|A|} - 1)^{|S|}$ can be asked for: $9$ of $15$ for two
states and two actions, and $27$ of $255$ for three states and two actions (the totals $15$ and
$255$ computed). To ask for the same action in every state, a reward has to depend on more than the
present state and action, and a dependence on the next state does not suffice (not formalized). Not
claimed: optimality from one start state only (policies that differ only on states that are never
reached are then equally good, so the sets need not be boxes in the same sense), stochastic
policies, rewards that depend on the history, or how to find a reward from data.

## References

* Puterman, *Markov Decision Processes*, Section 6.3; Bellman 1957 (not read; unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent randomized policies, values
  and the goal (1.1)) and Theorem 1.7 (§1.1.3) (the source works with rewards in $[0, 1]$ and
  defines the optimal value as a supremum) (not read; unverified).
* D. Abel, W. Dabney, A. Harutyunyan, M. K. Ho, M. L. Littman, D. Precup and S. Singh, *On the
  Expressivity of Markov Reward*, Advances in Neural Information Processing Systems 34 (2021) (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.OptimalPolicySets

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **The process with the same transitions and a new reward.** For a Markov decision process $M$
and a reward $r : S \times A \to \mathbb{R}$, the process with reward $r$ and the transition
probabilities of $M$.

Source: introduced here. -/
def withReward (M : MDP S A ℝ) (r : S → A → ℝ) : MDP S A ℝ := ⟨r, M.prob⟩

/-- **The deterministic stationary policies that are optimal at every state.** Let $M$ be a Markov
decision process with a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$ be the discount. The set of deterministic stationary policies
$\pi : S \to A$ whose value $V^\pi$ equals the optimal value $V^*$ at every state.

Source: introduced here. -/
noncomputable def optimalPolicies (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : Set (S → A) :=
  {π | policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1}

/-- **Closure under mixing state by state.** A set $\Pi$ of deterministic stationary policies
$\pi : S \to A$ is closed under mixing state by state when, for all $\pi, \pi' \in \Pi$, every
policy $\pi''$ with $\pi''(s) \in \{\pi(s), \pi'(s)\}$ for every state $s$ is in $\Pi$.

Source: introduced here. -/
def IsMixClosed (P : Set (S → A)) : Prop :=
  ∀ π ∈ P, ∀ π' ∈ P, ∀ π'' : S → A, (∀ s, π'' s = π s ∨ π'' s = π' s) → π'' ∈ P

/-- **In a finite discounted Markov decision process, the deterministic stationary policies that are
optimal at every state form a box: they are the policies that choose, in every state $s$, an action
of the nonempty set $A_s$ of actions that maximize the optimal action value.** Let $M$ be a Markov
decision process with a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$ be the discount. Let $V^*$ be the optimal value and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s')$.

1. A deterministic stationary policy $\pi$ is optimal at every state if and only if
   $Q^*(s, \pi(s)) = \max_a Q^*(s, a)$ for every state $s$.
2. For every state $s$ the set $A_s$ of actions $a$ with $Q^*(s, a) = \max_{a'} Q^*(s, a')$ is
   nonempty.

So the set of policies optimal at every state is the box $\prod_s A_s$.

Source: derived here, except that the implication from right to left in item 1 (every deterministic
stationary policy that is greedy for the optimal value is optimal at every state) is a case of:
Puterman, *Markov Decision Processes*, Section 6.3; Bellman 1957 (not read; unverified); and, for
the values of history-dependent policies, of: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W.
Sun, *Reinforcement Learning: Theory and Algorithms*, June 27, 2026 draft, §1.1.1 (histories,
history-dependent randomized policies, values and the goal (1.1)) and Theorem 1.7 (§1.1.3) (the
source works with rewards in $[0, 1]$ and defines the optimal value as a supremum) (not read;
unverified). -/
theorem optimal_policies_box (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    optimalPolicies M γ hM hγ0 hγ1 = Set.univ.pi (fun s =>
      {a | qValue M γ (optimalValue M γ hM hγ0 hγ1) s a =
        bellman M γ (optimalValue M γ hM hγ0 hγ1) s}) ∧
    ∀ s, {a | qValue M γ (optimalValue M γ hM hγ0 hγ1) s a =
        bellman M γ (optimalValue M γ hM hγ0 hγ1) s}.Nonempty := by
  set V := optimalValue M γ hM hγ0 hγ1 with hV
  have hb : bellman M γ V = V := bellman_optimalValue hM hγ0 hγ1
  refine ⟨Set.ext fun π => ?_, fun s => ⟨greedy M γ V s, qValue_greedy V s⟩⟩
  change policyValue M γ hM hγ0 hγ1 π = V ↔ ∀ s ∈ Set.univ, qValue M γ V s (π s) = bellman M γ V s
  constructor
  · intro h s _
    have h1 := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s
    rw [h] at h1
    simp only [policyBellman] at h1
    rw [h1]
    exact (congrFun hb s).symm
  · intro h
    have hfix : policyBellman M γ π V = V := funext fun s => by
      simp only [policyBellman]
      rw [h s (Set.mem_univ s)]
      exact congrFun hb s
    exact (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π hfix).symm

/-- **For every family of nonempty sets $A_s$ of actions, one for each state, the reward $0$ on the
actions of $A_s$ and $-1$ on the others makes the box $\prod_s A_s$ exactly the set of deterministic
stationary policies that are optimal at every state, whatever the transitions and the discount.**
Let $M$ be a Markov decision process with a finite set $S$ of states, a finite nonempty set $A$ of
actions, a discount $0 \le \gamma < 1$ and transition probabilities $P(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$; its own reward plays no role below. For nonempty sets
$A_s \subseteq A$, let $r(s, a) = 0$ for $a \in A_s$ and $r(s, a) = -1$ otherwise. Then the
deterministic stationary policies that are optimal at every state for the reward $r$ and the
transitions of $M$ are exactly the policies $\pi$ with $\pi(s) \in A_s$ for every $s$.

The optimal value is then $0$ at every state.

Source: derived here. -/
theorem every_box [DecidableEq A] (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (B : S → Finset A) (hB : ∀ s, (B s).Nonempty) :
    optimalPolicies (withReward M fun s a => if a ∈ B s then 0 else -1) γ hM hγ0 hγ1 =
      Set.univ.pi fun s => (B s : Set A) := by
  set r : S → A → ℝ := fun s a => if a ∈ B s then 0 else -1 with hr
  have hM' : (withReward M r).Stochastic := hM
  have hq : ∀ s a, qValue (withReward M r) γ (fun _ => 0) s a = r s a := fun s a => by
    simp [qValue, withReward]
  have hb : bellman (withReward M r) γ (fun _ => 0) = fun _ => 0 := by
    funext s
    simp only [bellman]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rw [hq]
      simp only [hr]
      split_ifs <;> norm_num
    · obtain ⟨a, ha⟩ := hB s
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ a))
      rw [hq]
      simp [hr, ha]
  have hV : (fun _ => (0 : ℝ)) = optimalValue (withReward M r) γ hM' hγ0 hγ1 :=
    eq_optimalValue_of_bellman_eq hM' hγ0 hγ1 hb
  rw [(optimal_policies_box (withReward M r) hM' hγ0 hγ1).1, ← hV, hb]
  congr 1
  funext s
  ext a
  change qValue (withReward M r) γ (fun _ => 0) s a = 0 ↔ a ∈ B s
  rw [hq]
  simp only [hr]
  split_ifs with h <;> simp [h]

/-- **With given transitions and discount, a set of deterministic stationary policies is the set of
policies optimal at every state for some reward if and only if it is nonempty and closed under
mixing state by state.** Let $M$ be a Markov decision process with a finite set $S$ of states, a
finite nonempty set $A$ of actions, a discount $0 \le \gamma < 1$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$; its own reward plays no role below. For
a set $\Pi$ of deterministic stationary policies, there is a reward $r$ such that, with the
transitions of $M$, the policies optimal at every state are exactly those of $\Pi$, if and only if
$\Pi$ is nonempty and, for all $\pi, \pi' \in \Pi$, every policy $\pi''$ with
$\pi''(s) \in \{\pi(s), \pi'(s)\}$ for every state $s$ is in $\Pi$.

On a finite set of states, the nonempty sets closed under mixing state by state are exactly the
boxes $\prod_s A_s$ with nonempty sides.

Source: derived here, except that the nonemptiness (a deterministic stationary policy that is
optimal at every state exists) is a case of: Puterman, *Markov Decision Processes*, Section 6.3;
Bellman 1957 (not read; unverified); and, for the values of history-dependent policies, of: A.
Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent randomized policies, values
and the goal (1.1)) and Theorem 1.7 (§1.1.3) (the source works with rewards in $[0, 1]$ and defines
the optimal value as a supremum) (not read; unverified). -/
theorem expressible_iff (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (P : Set (S → A)) :
    (∃ r : S → A → ℝ, optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P) ↔
      P.Nonempty ∧ IsMixClosed P := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    have hM' : (withReward M r).Stochastic := hM
    obtain ⟨hbox, hne⟩ := optimal_policies_box (withReward M r) hM' hγ0 hγ1
    have e : optimalPolicies (withReward M r) γ hM hγ0 hγ1 =
        optimalPolicies (withReward M r) γ hM' hγ0 hγ1 := rfl
    rw [e, hbox]
    refine ⟨⟨fun s => (hne s).some, fun s _ => (hne s).some_mem⟩, ?_⟩
    intro π hπ π' hπ' π'' h s _
    rcases h s with h | h <;> rw [h]
    · exact hπ s (Set.mem_univ s)
    · exact hπ' s (Set.mem_univ s)
  · rintro ⟨⟨π₀, hπ₀⟩, hmix⟩
    let B : S → Finset A := fun s => Finset.univ.filter fun a => ∃ π ∈ P, π s = a
    have hB : ∀ s, (B s).Nonempty := fun s =>
      ⟨π₀ s, Finset.mem_filter.2 ⟨Finset.mem_univ _, π₀, hπ₀, rfl⟩⟩
    refine ⟨fun s a => if a ∈ B s then 0 else -1, ?_⟩
    rw [every_box M hM hγ0 hγ1 B hB]
    ext π''
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      choose σ hσP hσ using h
      have key : ∀ T : Finset S, (fun s => if s ∈ T then π'' s else π₀ s) ∈ P := by
        intro T
        induction T using Finset.induction_on with
        | empty => simpa using hπ₀
        | insert t T ht ih =>
          refine hmix _ ih (σ t) (hσP t) _ fun s => ?_
          by_cases hst : s = t
          · subst hst
            right
            simp [hσ]
          · left
            simp [Finset.mem_insert, hst]
      simpa using key Finset.univ
    · intro h s
      exact ⟨π'', h, rfl⟩

/-- **With at least two states and two actions, no reward makes the constant policies exactly the
deterministic stationary policies that are optimal at every state.** Let $M$ be a Markov decision
process with a finite set $S$ of states, a finite nonempty set $A$ of actions, a discount
$0 \le \gamma < 1$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$; its own reward plays no role below. Let $s_1 \ne s_2$ be states and $a \ne b$ actions.
For every reward $r$, the set of deterministic stationary policies that are optimal at every state
for $r$ and the transitions of $M$ is not the set of policies that take the same action in every
state.

Source: derived here. -/
theorem constant_policies (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {s₁ s₂ : S} (hs : s₁ ≠ s₂) {a b : A} (hab : a ≠ b) (r : S → A → ℝ) :
    optimalPolicies (withReward M r) γ hM hγ0 hγ1 ≠ {π | ∃ c, ∀ s, π s = c} := by
  classical
  intro h
  obtain ⟨-, hmix⟩ := (expressible_iff M hM hγ0 hγ1 _).1 ⟨r, h⟩
  have hc := hmix (fun _ => a) ⟨a, fun _ => rfl⟩ (fun _ => b) ⟨b, fun _ => rfl⟩
    (fun s => if s = s₁ then a else b) fun s => by by_cases hs' : s = s₁ <;> simp [hs']
  obtain ⟨c, hc⟩ := hc
  have h1 := hc s₁
  have h2 := hc s₂
  simp only [ite_true, hs.symm, ite_false] at h1 h2
  exact hab (h1.trans h2.symm)

omit [Fintype A] [Nonempty A] in
/-- **When the transitions do not depend on the action, the values of two deterministic stationary
policies add up to the values of their two mixtures on any set of states, so no reward makes both
policies strictly better than both mixtures at a state.** Let $M$ be a Markov decision process with
a finite set $S$ of states, a finite nonempty set $A$ of actions, real rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$ be the discount. Suppose that $P(s, a, \cdot) = P(s, a', \cdot)$ for all states
$s$ and actions $a, a'$. With two states $s_1, s_2$, two actions $a, b$ and $T = \{s_1\}$, the
statement below says that $V^{aa} + V^{bb} = V^{ab} + V^{ba}$ at every start state, where $V^{ab}$
is the value of the policy that plays $a$ in $s_1$ and $b$ in $s_2$. In general, for deterministic
stationary policies $\pi, \pi'$ and a set $T$ of states, let $\mu$ play $\pi$ on $T$ and $\pi'$ off
$T$, and $\mu'$ play $\pi'$ on $T$ and $\pi$ off $T$.

1. $V^\pi + V^{\pi'} = V^\mu + V^{\mu'}$ at every state.
2. $\min(V^\pi(s), V^{\pi'}(s)) \le \max(V^\mu(s), V^{\mu'}(s))$ for every state $s$.

This holds for every reward.

Source: derived here. -/
theorem action_free_transitions (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hP : ∀ s a a', M.prob s a = M.prob s a') (π π' : S → A) (T : Set S)
    [DecidablePred (· ∈ T)] :
    policyValue M γ hM hγ0 hγ1 π + policyValue M γ hM hγ0 hγ1 π' =
      policyValue M γ hM hγ0 hγ1 (fun s => if s ∈ T then π s else π' s) +
        policyValue M γ hM hγ0 hγ1 (fun s => if s ∈ T then π' s else π s) ∧
    ∀ s, min (policyValue M γ hM hγ0 hγ1 π s) (policyValue M γ hM hγ0 hγ1 π' s) ≤
      max (policyValue M γ hM hγ0 hγ1 (fun s => if s ∈ T then π s else π' s) s)
        (policyValue M γ hM hγ0 hγ1 (fun s => if s ∈ T then π' s else π s) s) := by
  set μ : S → A := fun s => if s ∈ T then π s else π' s with hμ
  set μ' : S → A := fun s => if s ∈ T then π' s else π s with hμ'
  set V := policyValue M γ hM hγ0 hγ1 with hVdef
  have bell : ∀ ρ s, V ρ s = M.reward s (ρ s) + γ * ∑ s', M.prob s (π s) s' * V ρ s' := by
    intro ρ s
    have h := congrFun (policyBellman_policyValue hM hγ0 hγ1 ρ) s
    simp only [policyBellman, qValue] at h
    rw [hP s (ρ s) (π s)] at h
    exact h.symm
  have hrew : ∀ s, M.reward s (μ s) + M.reward s (μ' s) - M.reward s (π' s) = M.reward s (π s) :=
    fun s => by by_cases hs : s ∈ T <;> simp [hμ, hμ', hs]
  have hfix : policyBellman M γ π (fun s => V μ s + V μ' s - V π' s) =
      fun s => V μ s + V μ' s - V π' s := by
    funext s
    simp only [policyBellman, qValue]
    rw [bell μ s, bell μ' s, bell π' s, ← hrew s]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have heq := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π hfix
  have hsum : V π + V π' = V μ + V μ' := by
    funext s
    have := congrFun heq s
    simp only [Pi.add_apply]
    linarith
  refine ⟨hsum, fun s => ?_⟩
  have := congrFun hsum s
  simp only [Pi.add_apply] at this
  have h1 := min_le_left (V π s) (V π' s)
  have h2 := min_le_right (V π s) (V π' s)
  have h3 := le_max_left (V μ s) (V μ' s)
  have h4 := le_max_right (V μ s) (V μ' s)
  linarith

/-- **With given transitions and discount, the number of sets of deterministic stationary policies
that are the set of policies optimal at every state for some reward is $(2^{|A|} - 1)^{|S|}$.** Let
$M$ be a Markov decision process with a finite set $S$ of states, a finite nonempty set $A$ of
actions, a discount $0 \le \gamma < 1$ and transition probabilities $P(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$; its own reward plays no role below. The number of sets $\Pi$
of deterministic stationary policies for which some reward $r$ makes, with the transitions of $M$,
the policies optimal at every state exactly those of $\Pi$ is $(2^{|A|} - 1)^{|S|}$.

Source: derived here. -/
theorem count_expressible (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    {P : Set (S → A) | ∃ r : S → A → ℝ, optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P}.ncard =
      (2 ^ Fintype.card A - 1) ^ Fintype.card S := by
  classical
  let f : (S → {B : Finset A // B.Nonempty}) → Set (S → A) :=
    fun B => Set.univ.pi fun s => ((B s).1 : Set A)
  have hrange : {P : Set (S → A) | ∃ r : S → A → ℝ,
      optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P} = Set.range f := by
    ext P
    change (∃ r : S → A → ℝ, optimalPolicies (withReward M r) γ hM hγ0 hγ1 = P) ↔ P ∈ Set.range f
    rw [expressible_iff M hM hγ0 hγ1 P]
    constructor
    · rintro hP
      obtain ⟨r, hr⟩ := (expressible_iff M hM hγ0 hγ1 P).2 hP
      have hM' : (withReward M r).Stochastic := hM
      obtain ⟨hbox, hne⟩ := optimal_policies_box (withReward M r) hM' hγ0 hγ1
      let side := fun s => {a | qValue (withReward M r) γ
        (optimalValue (withReward M r) γ hM' hγ0 hγ1) s a =
          bellman (withReward M r) γ (optimalValue (withReward M r) γ hM' hγ0 hγ1) s}
      refine ⟨fun s => ⟨Finset.univ.filter (· ∈ side s), ?_⟩, ?_⟩
      · obtain ⟨a, ha⟩ := hne s
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
      · rw [← hr]
        change Set.univ.pi _ = optimalPolicies (withReward M r) γ hM' hγ0 hγ1
        rw [hbox]
        congr 1
        funext s
        ext a
        simp [side]
    · rintro ⟨B, rfl⟩
      exact (expressible_iff M hM hγ0 hγ1 _).1
        ⟨_, every_box M hM hγ0 hγ1 (fun s => (B s).1) fun s => (B s).2⟩
  have hinj : Function.Injective f := by
    intro B B' h
    funext s
    have hne : ∀ C : S → {B : Finset A // B.Nonempty},
        (Set.univ.pi fun s => ((C s).1 : Set A)).Nonempty := fun C =>
      Set.univ_pi_nonempty_iff.2 fun s => Finset.coe_nonempty.2 (C s).2
    have e1 := Set.eval_image_univ_pi (i := s) (hne B)
    have e2 := Set.eval_image_univ_pi (i := s) (hne B')
    have h' : (fun g => g s) '' f B = (fun g => g s) '' f B' := by rw [h]
    simp only [f] at h'
    rw [e1, e2] at h'
    exact Subtype.ext (Finset.coe_injective h')
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun]
  congr 1
  have hc : Fintype.card {B : Finset A // B.Nonempty} = Fintype.card {B : Finset A // ¬ B = ∅} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun B => Finset.nonempty_iff_ne_empty)
  rw [hc, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_subtype_eq]

end Cslib.Algorithms.Lean.MarkovDecision.OptimalPolicySets
