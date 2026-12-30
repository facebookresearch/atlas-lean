/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality

/-! # Rewards with a finite memory

For an instruction such as first fetching a key and then opening a door, the reward of a step
depends on what happened before, not only on the state. How much must an agent remember to act as
well as an agent that remembers everything?

A finite decision process has states $S$, actions $A$ and transition probabilities
$P(s' \mid s, a)$. A finite memory $Q$ starts at $q_0$ and is updated by $u(q, s, a, s')$ along each
transition; the reward of a step from $s$ with the action $a$ and the memory $q$ is $\rho(q, s, a)$.
The product process has the states $(q, s) \in Q \times S$.

* `memory`: the memory $q(h)$ after a history $h$.
* `productMDP`: the product process on $Q \times S$.
* `memoryValue`: the discounted value with memory
  $V^\pi(s_0) = \sum_t \gamma^t\, \mathbb E^\pi_{s_0} \rho(q(h_t), s_t, a_t)$ of a history-dependent
  policy $\pi$.
* `ofMemory`: the policy that plays $\sigma(q(h), s_t)$ after every history $h$ ending in $s_t$.
* `productMDP_stochastic`: the product process has transition probabilities.
* `memoryValue_le_optimalValue`: for $0 \le \gamma < 1$, every history-dependent policy has a value
  with memory at most the optimal value $V^*(q_0, s_0)$ of the product process.
* `isGreatest_memoryValue`: for $0 \le \gamma < 1$, the function $s \mapsto V^*(q_0, s)$ is the
  greatest value with memory over the history-dependent policies with all actions available, and
  every policy that plays a greedy action for $V^*$ at the pair (memory, state) attains it.
* `homeShop`, `shopVisited`, `homeAfterShop`, `homeShop_stochastic`: a process with two states, home
  and shop, a memory that records a visit to the shop and a reward for each step at home after that
  visit.
* `memoryValue_ofStationary_lt_homeShop`: in that process, for $0 < \gamma < 1$, the optimal value
  from home without a visit is $\gamma^2/(1 - \gamma)$, and every deterministic policy that sees
  only the state gets $\gamma^2/(1 - \gamma^2)$ or $0$, strictly less.

**Reading.** The memory is what the agent can compute from the history, knowing the update rule and
the start value; the reward is paid by the environment. When the reward depends on the history only
through a finite memory, for instance the stage reached in an instruction, a policy that remembers
only this memory is optimal, and the Bellman equation of the product process applies to the pairs
(memory, state), although the histories are unboundedly long. The value from $s_0$ does not depend
on the pairs $(q, s)$ that cannot be reached from $(q_0, s_0)$ (not formalized); the greedy
condition is asked at every pair only for simplicity. In the example the agent must go to the shop
once and then stay at home; with $\gamma = 9/10$ the best value from home is $81/10$, against
$81/19$ for always going and $0$ for always staying. Not claimed: that the smallest memory is found,
learning with an unknown memory, infinite memory sets, rewards that depend on the whole return,
randomized policies that see only the state.

## References

* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section 1.1.3), pp.
  3–7 (not read; unverified)
* R. Toro Icarte, T. Q. Klassen, R. Valenzano and S. A. McIlraith, *Reward machines: exploiting
  reward function structure in reinforcement learning*, Journal of Artificial Intelligence Research
  73 (2022), 173–208 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace RewardsWithMemory

open HistoryPolicy

variable {S A Q : Type u}

/-- **Memory after a history.** For a set $Q$ of memory values, a start value $q_0$, an update
$u(q, s, a, s')$ and a history $h = (s_0, a_0, s_1, \dots, s_t)$ of states and actions, the memory
$q(h)$ is defined along the transitions: $q(s_0) = q_0$, and $q(h, a, s') = u(q(h), s_t, a, s')$
when the history $h$ ending in $s_t$ is followed by the action $a$ and the state $s'$.

Source: introduced here. -/
def memory (upd : Q → S → A → S → Q) (q₀ : Q) : (t : ℕ) → History S A t → Q
  | 0, _ => q₀
  | t + 1, h => upd (memory upd q₀ t h.1) (History.last t h.1) h.2.1 h.2.2

/-- **Product process.** For a decision process with states $S$, actions $A$ and transition weights
$P(s' \mid s, a)$, a set $Q$ of memory values, an update $u(q, s, a, s')$ and rewards
$\rho(q, s, a)$, the product process has the states $(q, s) \in Q \times S$, the reward
$\rho(q, s, a)$ for the action $a$ at $(q, s)$, and the transition weight from $(q, s)$ to
$(q', s')$ under $a$ equal to $P(s' \mid s, a)$ if $q' = u(q, s, a, s')$ and $0$ otherwise. The
rewards of the original process are not used.

Source: introduced here. -/
def productMDP [DecidableEq Q] (M : MDP S A ℝ) (upd : Q → S → A → S → Q)
    (ρ : Q → S → A → ℝ) : MDP (Q × S) A ℝ where
  reward x a := ρ x.1 x.2 a
  prob x a y := if y.1 = upd x.1 x.2 a y.2 then M.prob x.2 a y.2 else 0

/-- **Value with memory.** For a decision process with finitely many states $S$ and actions $A$ and
transition probabilities $P(s' \mid s, a)$, a set $Q$ of memory values with a start value $q_0$, an
update $u(q, s, a, s')$ and rewards $\rho(q, s, a)$, a history-dependent randomized policy $\pi$, a
state $s_0$ and a real number $\gamma$,
$$V^\pi(s_0) = \sum_{t \ge 0} \gamma^t\, \mathbb E^\pi_{s_0}\bigl[\rho(q(h_t), s_t, a_t)\bigr],$$
where $h_t = (s_0, a_0, \dots, s_t)$, $q(h_t)$ is the memory after $h_t$ and $\mathbb E^\pi_{s_0}$
is the expectation under the law of the histories of $\pi$ from $s_0$; the infinite sum is $0$ when
the series does not converge. For $0 \le \gamma < 1$ and a finite set $Q$ the series converges
absolutely (not formalized).

Source: introduced here. -/
noncomputable def memoryValue [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ)
    (hM : M.Stochastic) (upd : Q → S → A → S → Q) (ρ : Q → S → A → ℝ) (q₀ : Q)
    {available : S → Set A} (π : HistoryPolicy available) (s₀ : S) (γ : ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * ∑ p : History S A t × (A × S),
    (law M hM π s₀ (t + 1) p).toReal * ρ (memory upd q₀ t p.1) (History.last t p.1) p.2.1

/-- **Policy that remembers only the memory.** For a set $Q$ of memory values with a start value
$q_0$, an update $u(q, s, a, s')$ and a map $\sigma : Q \times S \to A$, the history-dependent
policy that plays the action $\sigma(q(h), s_t)$ with probability one after every history $h$ ending
in the state $s_t$, where $q(h)$ is the memory after $h$. Every action is available.

Source: introduced here. -/
noncomputable def ofMemory (upd : Q → S → A → S → Q) (q₀ : Q) (σ : Q × S → A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (σ (memory upd q₀ t h, History.last t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- **For transition probabilities $P(s' \mid s, a)$ on finite sets, a finite set $Q$ of memory
values, an update $u$ and rewards $\rho$, the transition weights of the product process on
$Q \times S$ are nonnegative and sum to $1$.** Let $S$ and $Q$ be finite sets,
$P(s' \mid s, a) \ge 0$ with $\sum_{s'} P(s' \mid s, a) = 1$, $u(q, s, a, s') \in Q$ and
$\rho(q, s, a)$ real. Let $P^\otimes((q', s') \mid (q, s), a) = P(s' \mid s, a)$ if
$q' = u(q, s, a, s')$ and $0$ otherwise. Then $P^\otimes \ge 0$ and
$\sum_{(q', s')} P^\otimes((q', s') \mid (q, s), a) = 1$ for every $(q, s)$ and $a$.

Source: derived here. -/
theorem productMDP_stochastic [Fintype S] [Fintype Q] [DecidableEq Q] {M : MDP S A ℝ}
    (hM : M.Stochastic) (upd : Q → S → A → S → Q) (ρ : Q → S → A → ℝ) :
    (productMDP M upd ρ).Stochastic := by
  refine ⟨fun x a y ↦ ?_, fun x a ↦ ?_⟩
  · simp only [productMDP]
    split_ifs
    · exact hM.1 _ _ _
    · exact le_rfl
  · simp only [productMDP]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hM.2 _ _

/-! ### Writing the memory into the states -/

-- Forgetting the memory along a history of the product process.
private def proj : (t : ℕ) → History (Q × S) A t → History S A t
  | 0, x => x.2
  | t + 1, H => (proj t H.1, H.2.1, H.2.2.2)

-- Writing the memory into the states of a history.
private def lift (upd : Q → S → A → S → Q) (q₀ : Q) : (t : ℕ) → History S A t → History (Q × S) A t
  | 0, s => (q₀, s)
  | t + 1, h => (lift upd q₀ t h.1, h.2.1, (memory upd q₀ (t + 1) h, h.2.2))

-- The last state of a lifted history carries the memory.
private theorem last_lift (upd : Q → S → A → S → Q) (q₀ : Q) :
    ∀ (t : ℕ) (h : History S A t), History.last t (lift upd q₀ t h) =
      (memory upd q₀ t h, History.last t h)
  | 0, _ => rfl
  | _ + 1, _ => rfl

-- Forgetting the memory of a lifted history gives the history back.
private theorem proj_lift (upd : Q → S → A → S → Q) (q₀ : Q) :
    ∀ (t : ℕ) (h : History S A t), proj t (lift upd q₀ t h) = h
  | 0, _ => rfl
  | t + 1, h => by
      change (proj t (lift upd q₀ t h.1), h.2.1, h.2.2) = h
      rw [proj_lift upd q₀ t h.1]

-- The last state of a projected history is the state part of the last pair.
private theorem last_proj : ∀ (t : ℕ) (H : History (Q × S) A t),
    History.last t (proj t H) = (History.last t H).2
  | 0, _ => rfl
  | _ + 1, _ => rfl

variable [Fintype S] [Fintype A] [DecidableEq S] [Fintype Q] [DecidableEq Q]

-- The law of histories of a product policy that agrees with `π` on lifted histories gives a
-- lifted history the mass of the original history.
private theorem law_toReal_lift (M : MDP S A ℝ) (hM : M.Stochastic) (upd : Q → S → A → S → Q)
    (ρ : Q → S → A → ℝ) (q₀ : Q) {avail : S → Set A} {avail' : Q × S → Set A}
    (π : HistoryPolicy avail) (ψ : HistoryPolicy avail')
    (hψ : ∀ t h, ψ.actionLaw t (lift upd q₀ t h) = π.actionLaw t h) (s₀ : S) :
    ∀ (t : ℕ) (h : History S A t),
      (law (productMDP M upd ρ) (productMDP_stochastic hM upd ρ) ψ (q₀, s₀) t
        (lift upd q₀ t h)).toReal = (law M hM π s₀ t h).toReal
  | 0, s => by
      rw [law_toReal_apply, law_toReal_apply]
      simp only [weight, factors, History.origin, List.prod_nil, mul_one]
      change (if ((q₀, s) : Q × S) = (q₀, s₀) then (1 : ℝ) else 0) = if s = s₀ then 1 else 0
      by_cases hs : s = s₀ <;> simp [hs]
  | t + 1, h => by
      change (law _ _ ψ (q₀, s₀) (t + 1) (lift upd q₀ t h.1, h.2.1,
        (memory upd q₀ (t + 1) h, h.2.2))).toReal = _
      rw [law_toReal_apply_succ, law_toReal_lift M hM upd ρ q₀ π ψ hψ s₀ t h.1, hψ, last_lift,
        law_toReal_apply_succ]
      simp only [productMDP, memory, ite_true]

-- The law of histories of such a product policy gives mass `0` to the histories that are not
-- lifted.
private theorem law_toReal_eq_zero (M : MDP S A ℝ) (hM : M.Stochastic)
    (upd : Q → S → A → S → Q) (ρ : Q → S → A → ℝ) (q₀ : Q) {avail : S → Set A}
    {avail' : Q × S → Set A} (π : HistoryPolicy avail) (ψ : HistoryPolicy avail')
    (s₀ : S) : ∀ (t : ℕ) (H : History (Q × S) A t), (∀ h, H ≠ lift upd q₀ t h) →
      (law (productMDP M upd ρ) (productMDP_stochastic hM upd ρ) ψ (q₀, s₀) t H).toReal = 0
  | 0, H, hH => by
      obtain ⟨q, s⟩ := H
      rw [law_toReal_apply]
      simp only [weight, factors, History.origin, List.prod_nil, mul_one]
      have hq : (q, s) ≠ (q₀, s₀) := fun e ↦ hH s (by
        rw [Prod.mk.injEq] at e
        rw [e.1]
        rfl)
      change (if ((q, s) : Q × S) = (q₀, s₀) then (1 : ℝ) else 0) = 0
      rw [ite_eq_right_iff.2 fun e ↦ absurd e hq]
  | t + 1, H, hH => by
      obtain ⟨H', a, q', s'⟩ := H
      rw [law_toReal_apply_succ]
      by_cases hc : ∃ h', H' = lift upd q₀ t h'
      · obtain ⟨h', rfl⟩ := hc
        have hq : q' ≠ upd (memory upd q₀ t h') (History.last t h') a s' := fun e ↦
          hH (h', a, s') (by rw [e]; rfl)
        rw [last_lift]
        simp only [productMDP, hq, ite_false, mul_zero]
      · push Not at hc
        rw [law_toReal_eq_zero M hM upd ρ q₀ π ψ s₀ t H' hc, zero_mul, zero_mul]

-- Under the same agreement, sums against the two laws of histories correspond through the lift.
private theorem sum_law_eq (M : MDP S A ℝ) (hM : M.Stochastic) (upd : Q → S → A → S → Q)
    (ρ : Q → S → A → ℝ) (q₀ : Q) {avail : S → Set A} {avail' : Q × S → Set A}
    (π : HistoryPolicy avail) (ψ : HistoryPolicy avail')
    (hψ : ∀ t h, ψ.actionLaw t (lift upd q₀ t h) = π.actionLaw t h) (s₀ : S) (t : ℕ)
    (F : History (Q × S) A t → ℝ) :
    ∑ H, (law (productMDP M upd ρ) (productMDP_stochastic hM upd ρ) ψ (q₀, s₀) t H).toReal *
        F H = ∑ h, (law M hM π s₀ t h).toReal * F (lift upd q₀ t h) := by
  classical
  have hinj : Function.Injective (lift upd q₀ t) := fun h h' e ↦ by
    rw [← proj_lift upd q₀ t h, e, proj_lift]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (lift upd q₀ t))) ?_,
    Finset.sum_image fun x _ y _ e ↦ hinj e]
  · exact Finset.sum_congr rfl fun h _ ↦ by rw [law_toReal_lift M hM upd ρ q₀ π ψ hψ s₀ t h]
  · intro H _ hH
    rw [law_toReal_eq_zero M hM upd ρ q₀ π ψ s₀ t H fun h e ↦ hH (by simp [e]), zero_mul]

-- Under the same agreement, the value with memory is the value of the product policy.
private theorem memoryValue_eq (M : MDP S A ℝ) (hM : M.Stochastic) (upd : Q → S → A → S → Q)
    (ρ : Q → S → A → ℝ) (q₀ : Q) {avail : S → Set A} {avail' : Q × S → Set A}
    (π : HistoryPolicy avail) (ψ : HistoryPolicy avail')
    (hψ : ∀ t h, ψ.actionLaw t (lift upd q₀ t h) = π.actionLaw t h) (s₀ : S) (γ : ℝ) :
    memoryValue M hM upd ρ q₀ π s₀ γ =
      discountedValue (productMDP M upd ρ) (productMDP_stochastic hM upd ρ) ψ (q₀, s₀) γ := by
  unfold memoryValue discountedValue expectedReward
  congr 1
  funext t
  congr 1
  have h := sum_law_eq M hM upd ρ q₀ π ψ hψ s₀ (t + 1)
    (fun H ↦ (productMDP M upd ρ).reward (History.last t H.1) H.2.1)
  refine (h.trans ?_).symm
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change _ * (productMDP M upd ρ).reward (History.last t (lift upd q₀ t p.1)) p.2.1 = _
  rw [last_lift]
  rfl

variable [Nonempty A]

/-- **For a finite decision process, a finite memory with an update and rewards that depend on the
memory, the state and the action, and $0 \le \gamma < 1$, the value with memory of every
history-dependent randomized policy is at most the optimal value of the product process at the pair
(start memory, start state).** Let $S$ be a finite set of states, $A$ a finite nonempty set of
actions and $P(s' \mid s, a) \ge 0$ transition probabilities with $\sum_{s'} P(s' \mid s, a) = 1$.
Let $Q$ be a finite set of memory values with a start value $q_0$, an update $u(q, s, a, s')$ and
rewards $\rho(q, s, a)$. The memory after a history $h = (s_0, a_0, s_1, \dots, s_t)$ is $q(h)$,
with $q(s_0) = q_0$ and $q(h, a, s') = u(q(h), s_t, a, s')$. For a history-dependent randomized
policy $\pi$ and $0 \le \gamma < 1$, the value with memory from $s_0$ is
$V^\pi(s_0) = \sum_{t \ge 0} \gamma^t\, \mathbb E^\pi_{s_0}[\rho(q(h_t), s_t, a_t)]$, where
$h_t = (s_0, a_0, \dots, s_t)$ and $\mathbb E^\pi_{s_0}$ is the expectation under the law of the
histories of $\pi$ from $s_0$. The product process has the states $Q \times S$: from $(q, s)$ the
action $a$ leads to $(u(q, s, a, s'), s')$ with probability $P(s' \mid s, a)$ and pays
$\rho(q, s, a)$. Let $V^*$ be its optimal value, the unique function on $Q \times S$ with
$V^*(x) = \max_{a} \bigl(\rho(x, a) + \gamma \sum_{y} P^\otimes(y \mid x, a) V^*(y)\bigr)$, where
$P^\otimes$ are the transition probabilities of the product process. Then for every
history-dependent randomized policy $\pi$, whichever sets of available actions restrict it, and
every state $s_0$, $$V^\pi(s_0) \le V^*(q_0, s_0).$$ The right side allows all actions, so for a
policy restricted to fewer actions it is only an upper bound.

Source: derived here, except that for a memory with one value, with the product process identified
with the original one, this is the statement that no history-dependent randomized policy beats the
optimal value: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning:
Theory and Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section
1.1.3), pp. 3–7, which works with rewards in $[0, 1]$ and defines the optimal value as a supremum
over all policies (not read; unverified). Background: R. Toro Icarte, T. Q. Klassen, R. Valenzano
and S. A. McIlraith, *Reward machines: exploiting reward function structure in reinforcement
learning*, Journal of Artificial Intelligence Research 73 (2022), 173–208 (not read; unverified). -/
theorem memoryValue_le_optimalValue (M : MDP S A ℝ) (hM : M.Stochastic)
    (upd : Q → S → A → S → Q) (ρ : Q → S → A → ℝ) (q₀ : Q) {available : S → Set A}
    (π : HistoryPolicy available) (s₀ : S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    memoryValue M hM upd ρ q₀ π s₀ γ ≤
      optimalValue (productMDP M upd ρ) γ (productMDP_stochastic hM upd ρ) hγ0 hγ1 (q₀, s₀) := by
  -- The product policy that forgets the memory and plays `π`.
  let ψ : HistoryPolicy (fun x : Q × S ↦ available x.2) :=
    { actionLaw := fun t H ↦ π.actionLaw t (proj t H)
      available_mass := fun t H a ha ↦ π.available_mass t (proj t H) a (by rwa [last_proj]) }
  rw [memoryValue_eq M hM upd ρ q₀ π ψ (fun t h ↦ by simp [ψ, proj_lift]) s₀ γ]
  exact discountedValue_le_optimalValue _ _ ψ _ hγ0 hγ1

/-- **For a finite decision process with all actions available, a finite memory with an update and
rewards that depend on the memory, the state and the action, and $0 \le \gamma < 1$, the optimal
value of the product process at (start memory, $s$) is the greatest value with memory over all
history-dependent randomized policies, and every policy that plays at each step a greedy action for
it at the pair (memory, state) attains it from every state.** Let $S$ be a finite set of states, $A$
a finite nonempty set of actions and $P(s' \mid s, a) \ge 0$ transition probabilities with
$\sum_{s'} P(s' \mid s, a) = 1$. Let $Q$ be a finite set of memory values with a start value $q_0$,
an update $u(q, s, a, s')$ and rewards $\rho(q, s, a)$. The memory after a history
$h = (s_0, a_0, s_1, \dots, s_t)$ is $q(h)$, with $q(s_0) = q_0$ and
$q(h, a, s') = u(q(h), s_t, a, s')$. For a history-dependent randomized policy $\pi$ and
$0 \le \gamma < 1$, the value with memory from $s_0$ is
$V^\pi(s_0) = \sum_{t \ge 0} \gamma^t\, \mathbb E^\pi_{s_0}[\rho(q(h_t), s_t, a_t)]$, where
$h_t = (s_0, a_0, \dots, s_t)$ and $\mathbb E^\pi_{s_0}$ is the expectation under the law of the
histories of $\pi$ from $s_0$. The product process has the states $Q \times S$: from $(q, s)$ the
action $a$ leads to $(u(q, s, a, s'), s')$ with probability $P(s' \mid s, a)$ and pays
$\rho(q, s, a)$. Let $V^*$ be its optimal value, the unique function on $Q \times S$ with
$V^*(x) = \max_{a} \bigl(\rho(x, a) + \gamma \sum_{y} P^\otimes(y \mid x, a) V^*(y)\bigr)$, where
$P^\otimes$ are the transition probabilities of the product process. Every action is available at
every state. Then:

1. $s \mapsto V^*(q_0, s)$ is the greatest element, for the pointwise order, of the set of functions
   $s \mapsto V^\pi(s)$ over the history-dependent randomized policies $\pi$;
2. for every map $\sigma : Q \times S \to A$ such that $\sigma(x)$ maximizes
   $\rho(x, a) + \gamma \sum_y P^\otimes(y \mid x, a) V^*(y)$ over $a$ at every $x \in Q \times S$,
   the policy that plays $\sigma(q(h), s_t)$ after every history $h$ ending in $s_t$ has the value
   $V^*(q_0, s_0)$ from every state $s_0$.

Source: derived here, except that for a memory with one value, with the product process identified
with the original one, this is the statement that deterministic stationary policies suffice: A.
Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, working draft of June 27, 2026, Section 1.1.1 and Theorem 1.7 (Section 1.1.3), pp. 3–7,
which works with rewards in $[0, 1]$ and defines the optimal value as a supremum over all policies
(not read; unverified). Background: R. Toro Icarte, T. Q. Klassen, R. Valenzano and S. A. McIlraith,
*Reward machines: exploiting reward function structure in reinforcement learning*, Journal of
Artificial Intelligence Research 73 (2022), 173–208 (not read; unverified). -/
theorem isGreatest_memoryValue (M : MDP S A ℝ) (hM : M.Stochastic)
    (upd : Q → S → A → S → Q) (ρ : Q → S → A → ℝ) (q₀ : Q) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    IsGreatest (Set.range fun (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s : S) =>
        memoryValue M hM upd ρ q₀ π s γ)
      (fun s => optimalValue (productMDP M upd ρ) γ (productMDP_stochastic hM upd ρ) hγ0 hγ1
        (q₀, s)) ∧
      ∀ σ : Q × S → A,
        (∀ x a, qValue (productMDP M upd ρ) γ
            (optimalValue (productMDP M upd ρ) γ (productMDP_stochastic hM upd ρ) hγ0 hγ1) x a ≤
          qValue (productMDP M upd ρ) γ
            (optimalValue (productMDP M upd ρ) γ (productMDP_stochastic hM upd ρ) hγ0 hγ1) x
            (σ x)) →
        (fun s => memoryValue M hM upd ρ q₀ (ofMemory upd q₀ σ) s γ) =
          fun s => optimalValue (productMDP M upd ρ) γ (productMDP_stochastic hM upd ρ) hγ0 hγ1
            (q₀, s) := by
  set P := productMDP M upd ρ
  set hP := productMDP_stochastic hM upd ρ
  -- The policy with memory that plays `σ` agrees with the stationary policy `σ` of the product.
  have hval : ∀ (σ : Q × S → A) (s : S), memoryValue M hM upd ρ q₀ (ofMemory upd q₀ σ) s γ =
      discountedValue P hP (ofStationary σ) (q₀, s) γ := fun σ s ↦
    memoryValue_eq M hM upd ρ q₀ (ofMemory upd q₀ σ) (ofStationary σ)
      (fun t h ↦ by simp [ofMemory, last_lift]) s γ
  refine ⟨⟨⟨ofMemory upd q₀ (greedy P γ (optimalValue P γ hP hγ0 hγ1)), ?_⟩, ?_⟩, ?_⟩
  · funext s
    dsimp only
    rw [hval]
    exact discountedValue_ofStationary_greedy P hP (q₀, s) hγ0 hγ1
  · rintro V ⟨π, rfl⟩ s
    exact memoryValue_le_optimalValue M hM upd ρ q₀ π s hγ0 hγ1
  · intro σ hσ
    funext s
    rw [hval]
    exact discountedValue_ofStationary_eq_optimalValue P hP (q₀, s) hγ0 hγ1 hσ

/-! ### Fetching before acting -/

/-- **Home and shop.** The decision process with the two states home ($\mathrm{false}$) and shop
($\mathrm{true}$) and the two actions stay ($\mathrm{false}$) and go ($\mathrm{true}$): from home,
staying leads home and going leads to the shop; from the shop, every action leads home. All
transition probabilities are $0$ or $1$, and the rewards of the process are $0$.

Source: introduced here. -/
def homeShop : MDP Bool Bool ℝ where
  reward _ _ := 0
  prob s a s' := if s' = (!s && a) then 1 else 0

/-- **Memory of a visit to the shop.** The update of a memory with the two values not visited
($\mathrm{false}$) and visited ($\mathrm{true}$): after a transition to the state $s'$, the memory
$q$ becomes visited if $q$ is visited or $s'$ is the shop.

Source: introduced here. -/
def shopVisited (q _ _ s' : Bool) : Bool := q || s'

/-- **Reward for being at home after a visit to the shop.** The reward of a step with the memory $q$
from the state $s$: $1$ if the shop has been visited and $s$ is home, $0$ otherwise, whatever the
action.

Source: introduced here. -/
noncomputable def homeAfterShop (q s _ : Bool) : ℝ := if q && !s then 1 else 0

omit [Fintype S] [Fintype A] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Nonempty A] in
/-- **The transition weights of the home and shop process are nonnegative and sum to $1$.** In the
process with the states home and shop and the actions stay and go, where staying at home leads home,
going from home leads to the shop and every action at the shop leads home, the transition weights
are $0$ or $1$ and sum to $1$ over the next states.

Source: derived here. -/
theorem homeShop_stochastic : homeShop.Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [homeShop]
    split_ifs <;> norm_num
  · cases s <;> cases a <;> simp [homeShop]

/-- **In the home and shop process with a reward for each step at home after a visit to the shop and
$0 < \gamma < 1$, the optimal value from home without a visit is $\gamma^2/(1 - \gamma)$, and every
deterministic policy that sees only the state gets $\gamma^2/(1 - \gamma^2)$ or $0$, strictly
less.** Consider the process with the states home and shop and the actions stay and go, where
staying at home leads home, going from home leads to the shop and every action at the shop leads
home. The memory records whether the shop has been visited: it starts at not visited and becomes
visited after a transition to the shop. A step from home with the shop visited pays $1$; every other
step pays $0$. Let $0 < \gamma < 1$, let $V^*$ be the optimal value of the product process with
discount $\gamma$ and let $V^\pi$ be the value with memory of a policy $\pi$ from home with the
start memory not visited. Then:

1. $V^*(\text{not visited}, \text{home}) = \gamma^2/(1 - \gamma)$;
2. for every map $\tau$ from states to actions, the policy that plays $\tau(s_t)$ after every
   history ending in $s_t$ has $V^\tau = \gamma^2/(1 - \gamma^2)$ if $\tau(\text{home})$ is go and
   $V^\tau = 0$ otherwise;
3. in both cases $V^\tau < \gamma^2/(1 - \gamma)$.

Source: derived here. -/
theorem memoryValue_ofStationary_lt_homeShop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    optimalValue (productMDP homeShop shopVisited homeAfterShop) γ
        (productMDP_stochastic homeShop_stochastic shopVisited homeAfterShop) hγ0.le hγ1
        (false, false) = γ ^ 2 / (1 - γ) ∧
      ∀ τ : Bool → Bool,
        memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false
            (ofStationary τ) false γ = (if τ false then γ ^ 2 / (1 - γ ^ 2) else 0) ∧
        memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false
            (ofStationary τ) false γ < γ ^ 2 / (1 - γ) := by
  set P := productMDP homeShop shopVisited homeAfterShop
  set hP := productMDP_stochastic homeShop_stochastic shopVisited homeAfterShop
  have h1γ : 0 < 1 - γ := by linarith
  -- The action values in the product process, for any values `W`.
  have hq : ∀ (W : Bool × Bool → ℝ) (q s a : Bool), qValue P γ W (q, s) a =
      homeAfterShop q s a + γ * W (q || (!s && a), !s && a) := by
    intro W q s a
    cases q <;> cases s <;> cases a <;>
      simp [qValue, P, productMDP, homeShop, shopVisited, Fintype.sum_prod_type]
  -- The optimal value.
  set V : Bool × Bool → ℝ := fun x ↦ if x.1 then (if x.2 then γ / (1 - γ) else 1 / (1 - γ))
    else (if x.2 then γ ^ 3 / (1 - γ) else γ ^ 2 / (1 - γ)) with hV
  have hle : ∀ x a, qValue P γ V x a ≤ V x := by
    rintro ⟨q, s⟩ a
    rw [hq]
    have h2 : γ ^ 2 ≤ γ := by nlinarith
    cases q <;> cases s <;> cases a <;> simp [hV, homeAfterShop] <;>
      field_simp <;> nlinarith [mul_pos hγ0 hγ0]
  have heq : ∀ x, qValue P γ V x (!x.1) = V x := by
    rintro ⟨q, s⟩
    rw [hq]
    cases q <;> cases s <;> simp [hV, homeAfterShop]
    all_goals field_simp
    ring
  have hbell : bellman P γ V = V := by
    funext x
    exact le_antisymm (Finset.sup'_le _ _ fun a _ ↦ hle x a)
      (Finset.le_sup'_of_le _ (Finset.mem_univ (!x.1)) (heq x).ge)
  have hopt := eq_optimalValue_of_bellman_eq hP hγ0.le hγ1 hbell
  refine ⟨by rw [← hopt]; simp [hV], fun τ ↦ ?_⟩
  -- The values of the policies that see only the state.
  have hval : memoryValue homeShop homeShop_stochastic shopVisited homeAfterShop false
      (ofStationary τ) false γ = policyValue P γ hP hγ0.le hγ1 (fun x ↦ τ x.2) (false, false) := by
    rw [memoryValue_eq homeShop homeShop_stochastic shopVisited homeAfterShop false
      (ofStationary τ) (ofStationary fun x ↦ τ x.2) (fun t h ↦ by simp [last_lift]) false γ]
    exact discountedValue_ofStationary P hP (false, false) hγ0.le hγ1 _
  have hpos : 0 < γ ^ 2 / (1 - γ) := by positivity
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  rw [hval]
  cases hτ : τ false
  · set W : Bool × Bool → ℝ := fun x ↦ if x.1 then (if x.2 then γ / (1 - γ) else 1 / (1 - γ))
      else 0 with hW
    have hfix : policyBellman P γ (fun x ↦ τ x.2) W = W := by
      funext x
      obtain ⟨q, s⟩ := x
      simp only [policyBellman]
      rw [hq]
      cases q <;> cases s <;> simp [hW, homeAfterShop, hτ]
      all_goals field_simp
      ring
    rw [← eq_policyValue_of_policyBellman_eq hP hγ0.le hγ1 _ hfix]
    simp [hW, hpos]
  · set W : Bool × Bool → ℝ := fun x ↦ if x.1 then
      (if x.2 then γ / (1 - γ ^ 2) else 1 / (1 - γ ^ 2))
      else (if x.2 then γ ^ 3 / (1 - γ ^ 2) else γ ^ 2 / (1 - γ ^ 2)) with hW
    have hfix : policyBellman P γ (fun x ↦ τ x.2) W = W := by
      funext x
      obtain ⟨q, s⟩ := x
      simp only [policyBellman]
      rw [hq]
      cases q <;> cases s <;> simp [hW, homeAfterShop, hτ]
      all_goals field_simp
      ring
    rw [← eq_policyValue_of_policyBellman_eq hP hγ0.le hγ1 _ hfix]
    simp only [hW, Bool.false_eq_true, ite_false, ite_true, true_and]
    refine div_lt_div_of_pos_left (by positivity) h1γ (by nlinarith)

end RewardsWithMemory

end Cslib.Algorithms.Lean.MarkovDecision
