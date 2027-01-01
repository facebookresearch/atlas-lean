/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.UCT

/-!
# Switching rules for discounted policy iteration: Howard's rule and the simplex rule

Policy iteration evaluates the current policy and then switches the action at some states to an
action of largest action value. With admissible action sets $A(s)$ and discount $0 \le \gamma < 1$,
the gain of the policy $\pi$ at a state $s$ is
$g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$. Howard's policy iteration switches at every
state of positive gain, Simplex-PI at one state of largest gain. Do both rules keep the policy
admissible and never lower its value, and is a policy without positive gain optimal?

* `switchGain`, `IsHowardSwitch`, `IsSimplexSwitch`: for a stochastic Markov decision process with
  finitely many states, $0 \le \gamma < 1$ and nonempty finite admissible sets $A(s)$, the gain
  $g^\pi(s)$ and the steps of the two rules from $\pi$ to $\pi'$.
* `exists_isHowardSwitch_and_isSimplexSwitch`: for a stochastic Markov decision process with
  finitely many states, $0 \le \gamma < 1$ and nonempty finite admissible sets $A(s)$, a step of
  Howard's rule exists from every policy, and a step of the simplex rule exists from every policy
  with a positive gain at some state. When no gain is positive, the Howard step is the unchanged
  policy, representing the stopping condition, and no simplex step exists.
* `policyValue_le_of_switch`: for a stochastic Markov decision process with finitely many states,
  $0 \le \gamma < 1$ and nonempty finite admissible sets $A(s)$, a step of either rule from an
  admissible policy $\pi$ gives an admissible policy $\pi'$ with $V^\pi \le V^{\pi'}$ at every
  state.
* `policyValue_le_of_switchGain_nonpos`: for a stochastic Markov decision process with finitely many
  states, $0 \le \gamma < 1$ and nonempty finite admissible sets $A(s)$, the gains of an admissible
  policy $\pi$ are nonnegative, and if none is positive, then $V^\sigma \le V^\pi$ at every state
  for every admissible policy $\sigma$.
* `policyValue_eq_optimalValue_and_isHowardSwitch_greedy`: for a stochastic Markov decision process
  with finitely many states, a nonempty finite set of actions, all admissible, and
  $0 \le \gamma < 1$, a policy without a positive gain has the optimal value $V^*$, and taking the
  greedy action for $V^\pi$ where the gain is positive is a step of Howard's policy iteration.
* `withCopies`, `admissibleRenaming`: for a Markov decision process, nonempty finite admissible sets
  $A(s)$ and an action $a_0(s)$ at every state, the copied model, which gives every pair $(s, a)$
  with $a \notin A(s)$ the reward and the transition probabilities of $(s, a_0(s))$, and the
  renaming $\tilde\sigma$ of a policy, with $\tilde\sigma(s) = \sigma(s)$ if $\sigma(s) \in A(s)$
  and $\tilde\sigma(s) = a_0(s)$ otherwise.
* `withCopies_stochastic`: for a stochastic Markov decision process with finitely many states, the
  copied model is stochastic.
* `withCopies_reduction`: for a stochastic Markov decision process with finitely many states, a
  nonempty finite set of actions, nonempty finite admissible sets $A(s)$, $a_0(s) \in A(s)$ and
  $0 \le \gamma < 1$, the copied model, with every action admissible, gives every policy $\sigma$
  the value of $\tilde\sigma$ and every admissible policy its value, has as optimal value the
  largest value of an admissible policy, attained by one admissible policy at all states, gives
  every policy $\sigma$ the gains of $\tilde\sigma$, renames every step and every run of both rules
  into a step or a run of the same rule in the original model, and keeps every step of both rules
  from an admissible policy.
* `withCopies_classes`: for a Markov decision process with finitely many states and actions, real
  $\gamma$, nonempty finite admissible sets $A(s)$ and $a_0(s) \in A(s)$, the pairs of the copied
  model fall into $\sum_s |A(s)|$ classes of copies, and the pairs of a class have the same action
  value for every value function.

**Reading.** For a stochastic Markov decision process with finitely many states, nonempty finite
admissible action sets and $0 \le \gamma < 1$, both switching rules keep admissible policies
admissible and never lower the value at any state, and an admissible policy at which no state has a
positive gain has the largest value among admissible policies, at every state; when every action is
admissible, that value is the optimal value. With a nonempty finite set of actions and
$a_0(s) \in A(s)$, copying $a_0(s)$ into every inadmissible action gives a model with every action
admissible whose policy values, optimal value and gains are those of the admissible policies of the
original model, and neither rule's run changes, up to renaming copies. An argument that treats all
copies of a pair together therefore counts $\sum_s |A(s)|$ classes, not all pairs of a state and an
action.

## References

* B. Scherrer, *Improved and generalized upper bounds on the complexity of policy iteration*,
  Mathematics of Operations Research (2016).
* R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press (1960).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

/-- **Largest gain of a policy at a state, with admissible action sets.** Let $M$ be a Markov
decision process with finitely many states, real rewards $R(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let each
state $s$ have a nonempty finite set $A(s)$ of admissible actions. For a deterministic stationary
policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. The largest gain
of $\pi$ at $s$ is $g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$.

Source: the gain is that of B. Scherrer, *Improved and generalized upper bounds on the complexity of
policy iteration*, Mathematics of Operations Research (2016); written here for a Markov decision
process with expected rewards $R(s, a)$, which are $\sum_{s'} P(s, a, s') r(s, a, s')$ for rewards
$r(s, a, s')$ paid on the transitions. -/
noncomputable def switchGain (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (P : UCT.Menu S A) (π : S → A) (s : S) : ℝ :=
  (P.actions s).sup' (P.nonempty s) (qValue M γ (policyValue M γ hM hγ0 hγ1 π) s) -
    policyValue M γ hM hγ0 hγ1 π s

/-- **A step of Howard's policy iteration.** Let $M$ be a Markov decision process with finitely many
states, real rewards $R(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and
sum to $1$ over $s'$, let $0 \le \gamma < 1$, and let each state $s$ have a nonempty finite set
$A(s)$ of admissible actions. For a deterministic stationary policy $\pi$ let $V^\pi$ be its value
and $Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. A step of
Howard's policy iteration from $\pi$ to $\pi'$ takes at every state $s$ with $g^\pi(s) > 0$ an
action $\pi'(s) \in A(s)$ that maximizes $Q^\pi(s, \cdot)$ over $A(s)$, and keeps $\pi'(s) = \pi(s)$
at every other state; $g^\pi$ is the largest gain,
$g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$.

Source: the rule of R. A. Howard, *Dynamic Programming and Markov Processes*, MIT Press (1960), in
the form of B. Scherrer, *Improved and generalized upper bounds on the complexity of policy
iteration*, Mathematics of Operations Research (2016). -/
def IsHowardSwitch (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : UCT.Menu S A) (π π' : S → A) : Prop :=
  ∀ s, (0 < switchGain M γ hM hγ0 hγ1 P π s → π' s ∈ P.actions s ∧
      qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (π' s) =
        (P.actions s).sup' (P.nonempty s) (qValue M γ (policyValue M γ hM hγ0 hγ1 π) s)) ∧
    (switchGain M γ hM hγ0 hγ1 P π s ≤ 0 → π' s = π s)

/-- **A step of Simplex-PI.** Let $M$ be a Markov decision process with finitely many states, real
rewards $R(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, let $0 \le \gamma < 1$, and let each state $s$ have a nonempty finite set $A(s)$ of
admissible actions. For a deterministic stationary policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. A step of
Simplex-PI from $\pi$ to $\pi'$ chooses one state $s_0$ with $g^\pi(s_0) > 0$ and
$g^\pi(s) \le g^\pi(s_0)$ for every state $s$, takes at $s_0$ an action $\pi'(s_0) \in A(s_0)$ that
maximizes $Q^\pi(s_0, \cdot)$ over $A(s_0)$, and keeps $\pi'(s) = \pi(s)$ at every other state;
$g^\pi$ is the largest gain, $g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$.

Source: the rule of B. Scherrer, *Improved and generalized upper bounds on the complexity of policy
iteration*, Mathematics of Operations Research (2016). -/
def IsSimplexSwitch (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : UCT.Menu S A) (π π' : S → A) : Prop :=
  ∃ s₀, 0 < switchGain M γ hM hγ0 hγ1 P π s₀ ∧
    (∀ s, switchGain M γ hM hγ0 hγ1 P π s ≤ switchGain M γ hM hγ0 hγ1 P π s₀) ∧
    π' s₀ ∈ P.actions s₀ ∧
    qValue M γ (policyValue M γ hM hγ0 hγ1 π) s₀ (π' s₀) =
      (P.actions s₀).sup' (P.nonempty s₀) (qValue M γ (policyValue M γ hM hγ0 hγ1 π) s₀) ∧
    ∀ s, s ≠ s₀ → π' s = π s

-- The action value of the policy's own action is its value.
private lemma qValue_self (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (s : S) :
    qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (π s) = policyValue M γ hM hγ0 hγ1 π s :=
  congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s

-- Values above their Bellman image lie above the policy value.
private lemma policyValue_le_of_policyBellman_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : S → A) {V : S → ℝ} (h : policyBellman M γ σ V ≤ V) :
    policyValue M γ hM hγ0 hγ1 σ ≤ V := by
  have hle : ∀ n, (policyBellman M γ σ)^[n] V ≤ V := by
    intro n
    induction n with
    | zero => exact le_refl V
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (policyBellman_mono hM hγ0 σ ih).trans h
  have ht := ContractingWith.tendsto_iterate_fixedPoint (policyBellman_contracting hM hγ0 hγ1 σ) V
  intro s
  exact le_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp ht) fun n => hle n s

/-- **For a stochastic Markov decision process with finitely many states, nonempty finite admissible
action sets and $0 \le \gamma < 1$, a step of Howard's policy iteration or of Simplex-PI from an
admissible policy gives an admissible policy of value at least as large at every state.** Let $M$ be
a Markov decision process with finitely many states, real rewards $R(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
and let each state $s$ have a nonempty finite set $A(s)$ of admissible actions. For a deterministic
stationary policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. Let $\pi$ be a
policy with $\pi(s) \in A(s)$ at every state, and let $\pi'$ follow from $\pi$ by a step of Howard's
policy iteration or by a step of Simplex-PI. Then:

1. $\pi'(s) \in A(s)$ at every state $s$;
2. $V^\pi(s) \le V^{\pi'}(s)$ at every state $s$.

Source: in substance, item 2 is the policy improvement theorem of R. A. Howard, *Dynamic Programming
and Markov Processes*, MIT Press (1960); written here for the rules and the admissible action sets
of B. Scherrer, *Improved and generalized upper bounds on the complexity of policy iteration*,
Mathematics of Operations Research (2016). -/
theorem policyValue_le_of_switch (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : UCT.Menu S A) {π π' : S → A} (hπ : ∀ s, π s ∈ P.actions s)
    (h : IsHowardSwitch M γ hM hγ0 hγ1 P π π' ∨ IsSimplexSwitch M γ hM hγ0 hγ1 P π π') :
    (∀ s, π' s ∈ P.actions s) ∧ policyValue M γ hM hγ0 hγ1 π ≤ policyValue M γ hM hγ0 hγ1 π' := by
  set V := policyValue M γ hM hγ0 hγ1 π with hV
  -- at every state the new action is admissible and its action value is at least the value
  have key : ∀ s, π' s ∈ P.actions s ∧ V s ≤ qValue M γ V s (π' s) := by
    intro s
    have hmax : V s ≤ (P.actions s).sup' (P.nonempty s) (qValue M γ V s) := by
      exact (qValue_self hM hγ0 hγ1 π s).symm.le.trans (le_sup' (qValue M γ V s) (hπ s))
    rcases h with h | ⟨s₀, hpos, -, hmem, hq, hrest⟩
    · by_cases hg : 0 < switchGain M γ hM hγ0 hγ1 P π s
      · obtain ⟨hmem, hq⟩ := (h s).1 hg
        exact ⟨hmem, hq ▸ hmax⟩
      · rw [(h s).2 (not_lt.mp hg)]
        exact ⟨hπ s, (qValue_self hM hγ0 hγ1 π s).ge⟩
    · by_cases hs : s = s₀
      · subst hs
        exact ⟨hmem, hq ▸ hmax⟩
      · rw [hrest s hs]
        exact ⟨hπ s, (qValue_self hM hγ0 hγ1 π s).ge⟩
  exact ⟨fun s => (key s).1,
    le_policyValue_of_le_policyBellman hM hγ0 hγ1 π' fun s => (key s).2⟩

/-- **For a stochastic Markov decision process with finitely many states, nonempty finite admissible
action sets and $0 \le \gamma < 1$, the gains of an admissible policy are nonnegative, and an
admissible policy without a positive gain has the largest value among admissible policies, at every
state.** Let $M$ be a Markov decision process with finitely many states, real rewards $R(s, a)$ and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, and let each state $s$ have a nonempty finite set $A(s)$ of admissible actions.
For a deterministic stationary policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. Let $\pi$ be a
policy with $\pi(s) \in A(s)$ at every state, with largest gains
$g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$. Then:

1. $g^\pi(s) \ge 0$ at every state $s$;
2. if $g^\pi(s) \le 0$ at every state $s$, then $V^\sigma(s) \le V^\pi(s)$ at every state $s$ for
   every policy $\sigma$ with $\sigma(s) \in A(s)$ at every state.

Source: in substance, item 2 is the optimality test of policy iteration of R. A. Howard, *Dynamic
Programming and Markov Processes*, MIT Press (1960); written here for the admissible action sets of
B. Scherrer, *Improved and generalized upper bounds on the complexity of policy iteration*,
Mathematics of Operations Research (2016). -/
theorem policyValue_le_of_switchGain_nonpos (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : UCT.Menu S A) {π : S → A} (hπ : ∀ s, π s ∈ P.actions s) :
    (∀ s, 0 ≤ switchGain M γ hM hγ0 hγ1 P π s) ∧
    ((∀ s, switchGain M γ hM hγ0 hγ1 P π s ≤ 0) → ∀ σ : S → A, (∀ s, σ s ∈ P.actions s) →
      policyValue M γ hM hγ0 hγ1 σ ≤ policyValue M γ hM hγ0 hγ1 π) := by
  set V := policyValue M γ hM hγ0 hγ1 π with hV
  have hmax : ∀ s, V s ≤ (P.actions s).sup' (P.nonempty s) (qValue M γ V s) := fun s => by
    exact (qValue_self hM hγ0 hγ1 π s).symm.le.trans (le_sup' (qValue M γ V s) (hπ s))
  refine ⟨fun s => sub_nonneg.mpr (hmax s), fun hg σ hσ => ?_⟩
  refine policyValue_le_of_policyBellman_le hM hγ0 hγ1 σ fun s => ?_
  have h1 : qValue M γ V s (σ s) ≤ (P.actions s).sup' (P.nonempty s) (qValue M γ V s) :=
    le_sup' (qValue M γ V s) (hσ s)
  have h2 := hg s
  rw [switchGain] at h2
  exact h1.trans (by linarith)

/-- **For a stochastic Markov decision process with finitely many states, nonempty finite admissible
action sets and $0 \le \gamma < 1$, a step of Howard's policy iteration exists from every policy,
and a step of Simplex-PI exists from every policy with a positive gain at some state.** Let $M$ be a
Markov decision process with finitely many states, real rewards $R(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
and let each state $s$ have a nonempty finite set $A(s)$ of admissible actions. For a deterministic
stationary policy $\pi$ let $V^\pi$ be its value and
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values. With the largest
gain $g^\pi(s) = \max_{a \in A(s)} Q^\pi(s, a) - V^\pi(s)$:

1. from every deterministic stationary policy $\pi$ there is a step of Howard's policy iteration;
2. if $g^\pi(s) > 0$ at some state $s$, there is a step of Simplex-PI from $\pi$.

Source: derived here, for the rules of B. Scherrer, *Improved and generalized upper bounds on the
complexity of policy iteration*, Mathematics of Operations Research (2016). -/
theorem exists_isHowardSwitch_and_isSimplexSwitch (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (P : UCT.Menu S A) (π : S → A) :
    (∃ π', IsHowardSwitch M γ hM hγ0 hγ1 P π π') ∧
      ((∃ s, 0 < switchGain M γ hM hγ0 hγ1 P π s) →
        ∃ π', IsSimplexSwitch M γ hM hγ0 hγ1 P π π') := by
  classical
  set V := policyValue M γ hM hγ0 hγ1 π
  let g := switchGain M γ hM hγ0 hγ1 P π
  have hbest : ∀ s, ∃ a ∈ P.actions s,
      (P.actions s).sup' (P.nonempty s) (qValue M γ V s) = qValue M γ V s a :=
    fun s => exists_mem_eq_sup' (P.nonempty s) (qValue M γ V s)
  choose b hbmem hbq using hbest
  refine ⟨⟨fun s => if 0 < g s then b s else π s, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩,
    fun ⟨s₁, hs₁⟩ => ?_⟩
  · have hs' : 0 < g s := hs
    beta_reduce
    rw [ite_eq_left hs']
    exact ⟨hbmem s, (hbq s).symm⟩
  · have hs' : ¬ 0 < g s := not_lt.mpr hs
    beta_reduce
    rw [ite_eq_right hs']
  · obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image univ g ⟨s₁, mem_univ _⟩
    refine ⟨Function.update π s₀ (b s₀), s₀, lt_of_lt_of_le hs₁ (hs₀ s₁ (mem_univ _)),
      fun s => hs₀ s (mem_univ _), ?_, ?_, fun s hs => Function.update_of_ne hs _ _⟩
    · rw [Function.update_self]
      exact hbmem s₀
    · rw [Function.update_self]
      exact (hbq s₀).symm

/-- **With every action admissible, for a stochastic Markov decision process with finitely many
states and nonempty finite actions and $0 \le \gamma < 1$, a policy without a positive gain has the
optimal value, and switching to the greedy action where the gain is positive is a step of Howard's
policy iteration.** Let $M$ be a Markov decision process with finitely many states, a nonempty
finite set of actions, all admissible at every state, real rewards $R(s, a)$ and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. For a deterministic stationary policy $\pi$ let $V^\pi$ be its value,
$Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action values,
$g^\pi(s) = \max_a Q^\pi(s, a) - V^\pi(s)$ its largest gains, and $V^*$ the optimal value. Then:

1. if $g^\pi(s) \le 0$ at every state $s$, then $V^\pi = V^*$;
2. the policy that takes at every state $s$ with $g^\pi(s) > 0$ the chosen greedy action for
   $V^\pi$, of largest action value $Q^\pi(s, \cdot)$, and keeps $\pi(s)$ at every other state
   follows from $\pi$ by a step of Howard's policy iteration.

Source: in substance, item 1 is the optimality test of policy iteration of R. A. Howard, *Dynamic
Programming and Markov Processes*, MIT Press (1960); the rule of item 2 is that of B. Scherrer,
*Improved and generalized upper bounds on the complexity of policy iteration*, Mathematics of
Operations Research (2016). Derived here: the proofs. -/
theorem policyValue_eq_optimalValue_and_isHowardSwitch_greedy [Fintype A] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P : UCT.Menu S A)
    (hall : ∀ s, P.actions s = univ) (π : S → A) :
    ((∀ s, switchGain M γ hM hγ0 hγ1 P π s ≤ 0) →
      policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1) ∧
    IsHowardSwitch M γ hM hγ0 hγ1 P π (fun s => if 0 < switchGain M γ hM hγ0 hγ1 P π s then
      greedy M γ (policyValue M γ hM hγ0 hγ1 π) s else π s) := by
  have hadm : ∀ σ : S → A, ∀ s, σ s ∈ P.actions s := fun σ s => by rw [hall]; exact mem_univ _
  have hsup : ∀ (V : S → ℝ) s, (P.actions s).sup' (P.nonempty s) (qValue M γ V s) =
      bellman M γ V s := fun V s => Finset.sup'_congr (P.nonempty s) (hall s) fun _ _ => rfl
  refine ⟨fun hg => ?_, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · refine le_antisymm (policyValue_le_optimalValue hM hγ0 hγ1 π) ?_
    calc optimalValue M γ hM hγ0 hγ1
        = policyValue M γ hM hγ0 hγ1 (greedy M γ (optimalValue M γ hM hγ0 hγ1)) :=
          (policyValue_greedy hM hγ0 hγ1).symm
      _ ≤ policyValue M γ hM hγ0 hγ1 π :=
          (policyValue_le_of_switchGain_nonpos hM hγ0 hγ1 P (hadm π)).2 hg _ (hadm _)
  · beta_reduce
    rw [ite_eq_left hs]
    exact ⟨hadm _ s, by rw [qValue_greedy, hsup]⟩
  · beta_reduce
    rw [ite_eq_right (not_lt.mpr hs)]

/-- **Copies of admissible actions.** Let $M$ be a Markov decision process with real rewards
$R(s, a)$ and transition probabilities $P(s, a, s')$, let each state $s$ have a nonempty finite set
$A(s)$ of admissible actions, and let $a_0(s)$ be an action at every state $s$. The copied model
has, at a state $s$ and an action $a$, the reward and the transition probabilities of $(s, a)$ if
$a \in A(s)$, and those of $(s, a_0(s))$ otherwise. When $a_0(s) \in A(s)$, every action is
available in it, and each action outside $A(s)$ is a copy of the admissible action $a_0(s)$.

Source: introduced here, as notation for the reduction of the admissible action sets of B. Scherrer,
*Improved and generalized upper bounds on the complexity of policy iteration*, Mathematics of
Operations Research (2016) to one action set available at every state. -/
def withCopies [DecidableEq A] (M : MDP S A ℝ) (P : UCT.Menu S A) (a₀ : S → A) : MDP S A ℝ where
  reward s a := M.reward s (if a ∈ P.actions s then a else a₀ s)
  prob s a := M.prob s (if a ∈ P.actions s then a else a₀ s)

/-- **Renaming of copies.** Let each state $s$ have a nonempty finite set $A(s)$ of admissible
actions, and let $a_0(s)$ be an action at every state $s$. A deterministic stationary policy
$\sigma$ is renamed into the policy $\tilde\sigma$ with $\tilde\sigma(s) = \sigma(s)$ if
$\sigma(s) \in A(s)$ and $\tilde\sigma(s) = a_0(s)$ otherwise, which replaces every copy by the
action it copies.

Source: introduced here, as notation for the reduction of the admissible action sets of B. Scherrer,
*Improved and generalized upper bounds on the complexity of policy iteration*, Mathematics of
Operations Research (2016) to one action set available at every state. -/
def admissibleRenaming [DecidableEq A] (P : UCT.Menu S A) (a₀ : S → A) (σ : S → A) : S → A :=
  fun s => if σ s ∈ P.actions s then σ s else a₀ s

/-- **The copied model of a stochastic Markov decision process is stochastic.** Let $M$ be a Markov
decision process with finitely many states and transition probabilities $P(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$, let each state $s$ have a nonempty finite set $A(s)$ of
admissible actions, and let $a_0(s)$ be an action at every state $s$. The model that gives every
pair $(s, a)$ with $a \notin A(s)$ the reward and the transition probabilities of $(s, a_0(s))$ also
has transition probabilities that are nonnegative and sum to $1$ over $s'$.

Source: derived here. -/
theorem withCopies_stochastic [DecidableEq A] (hM : M.Stochastic) (P : UCT.Menu S A)
    (a₀ : S → A) : (withCopies M P a₀).Stochastic :=
  ⟨fun s _ s' => hM.1 s _ s', fun s _ => hM.2 s _⟩

-- The value of a policy in the copied model is the value of its renaming.
private lemma policyValue_withCopies [DecidableEq A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (P : UCT.Menu S A) (a₀ : S → A) (σ : S → A) :
    policyValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 σ =
      policyValue M γ hM hγ0 hγ1 (admissibleRenaming P a₀ σ) :=
  eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _
    (policyBellman_policyValue (withCopies_stochastic hM P a₀) hγ0 hγ1 σ)

-- An admissible policy is its own renaming.
omit [Fintype S] in
private lemma admissibleRenaming_of_mem [DecidableEq A] {P : UCT.Menu S A} (a₀ : S → A)
    {π : S → A} (hπ : ∀ s, π s ∈ P.actions s) : admissibleRenaming P a₀ π = π :=
  funext fun s => ite_eq_left (hπ s)

-- A renamed policy is admissible.
omit [Fintype S] in
private lemma admissibleRenaming_mem [DecidableEq A] {P : UCT.Menu S A} {a₀ : S → A}
    (ha₀ : ∀ s, a₀ s ∈ P.actions s) (σ : S → A) (s : S) :
    admissibleRenaming P a₀ σ s ∈ P.actions s := by
  unfold admissibleRenaming
  split_ifs with h
  · exact h
  · exact ha₀ s

-- The largest action value over all actions in the copied model is the largest over the admissible
-- actions in the original model.
private lemma sup'_withCopies [DecidableEq A] [Fintype A] {P Q : UCT.Menu S A}
    (hQ : ∀ s, Q.actions s = univ) {a₀ : S → A} (ha₀ : ∀ s, a₀ s ∈ P.actions s) (V : S → ℝ)
    (s : S) : (Q.actions s).sup' (Q.nonempty s) (qValue (withCopies M P a₀) γ V s) =
      (P.actions s).sup' (P.nonempty s) (qValue M γ V s) := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (Finset.sup'_le _ _ fun a ha => ?_)
  · change qValue M γ V s (if a ∈ P.actions s then a else a₀ s) ≤ _
    refine le_sup' (qValue M γ V s) ?_
    split_ifs with h
    · exact h
    · exact ha₀ s
  · have hq : qValue M γ V s a = qValue (withCopies M P a₀) γ V s a := by
      change _ = qValue M γ V s (if a ∈ P.actions s then a else a₀ s)
      rw [ite_eq_left ha]
    rw [hq]
    exact le_sup' (qValue (withCopies M P a₀) γ V s) (by rw [hQ]; exact mem_univ a)

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions, nonempty finite admissible sets and $0 \le \gamma < 1$, giving every inadmissible pair the
reward and the transitions of an admissible action changes no value of an admissible policy, has the
largest value of an admissible policy as optimal value, and changes neither the gains nor the runs
of both switching rules, up to renaming copies.** Let $M$ be a Markov decision process with finitely
many states, a nonempty finite set of actions, real rewards $R(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, let each state
$s$ have a nonempty finite set $A(s)$ of admissible actions, and let $a_0(s) \in A(s)$ at every
state $s$. Let $M'$ be the copied model, which gives every pair $(s, a)$ with $a \notin A(s)$ the
reward and the transition probabilities of $(s, a_0(s))$, and in which every action is admissible.
Write $V^\sigma$ and $V'^\sigma$ for the values of a deterministic stationary policy $\sigma$ in $M$
and $M'$, $V'^*$ for the optimal value of $M'$, $g^\pi$ for the largest gains over $A(s)$ in $M$ and
$g'^\pi$ for the largest gains over all actions in $M'$, and $\tilde\sigma$ for the renaming with
$\tilde\sigma(s) = \sigma(s)$ if $\sigma(s) \in A(s)$ and $\tilde\sigma(s) = a_0(s)$ otherwise.
Then:

1. $V'^\sigma = V^{\tilde\sigma}$ for every policy $\sigma$, and $V'^\pi = V^\pi$ for every policy
   $\pi$ with $\pi(s) \in A(s)$ at every state;
2. at every state $s$, $V'^*(s)$ is the largest value $V^\pi(s)$ of a policy $\pi$ with
   $\pi(s) \in A(s)$ at every state, and one such policy $\pi$ has $V^\pi = V'^*$ at every state;
3. $g'^\sigma(s) = g^{\tilde\sigma}(s)$ at every state $s$ for every policy $\sigma$, and
   $g'^\pi(s) = g^\pi(s)$ at every state $s$ for every policy $\pi$ with $\pi(s) \in A(s)$ at every
   state;
4. for all policies $\sigma$ and $\sigma'$: if $\sigma'$ follows from $\sigma$ by a step of Howard's
   policy iteration, or of Simplex-PI, in $M'$ with every action admissible, then $\tilde\sigma'$
   follows from $\tilde\sigma$ by a step of the same rule in $M$ with the sets $A(s)$;
5. for every policy $\pi$ with $\pi(s) \in A(s)$ at every state and every policy $\pi'$: if $\pi'$
   follows from $\pi$ by a step of Howard's policy iteration, or of Simplex-PI, in $M$ with the sets
   $A(s)$, then $\pi'$ follows from $\pi$ by a step of the same rule in $M'$ with every action
   admissible;
6. for every sequence of policies $\sigma_0, \sigma_1, \dots$: if $\sigma_{t+1}$ follows from
   $\sigma_t$ by a step of Howard's policy iteration, or of Simplex-PI, in $M'$ for every $t$, then
   $\tilde\sigma_{t+1}$ follows from $\tilde\sigma_t$ by a step of the same rule in $M$ for every
   $t$.

Source: derived here, with its proof, for the admissible action sets and the rules of B. Scherrer,
*Improved and generalized upper bounds on the complexity of policy iteration*, Mathematics of
Operations Research (2016). -/
theorem withCopies_reduction [Fintype A] [Nonempty A] [DecidableEq A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (P Q : UCT.Menu S A) (hQ : ∀ s, Q.actions s = univ)
    {a₀ : S → A} (ha₀ : ∀ s, a₀ s ∈ P.actions s) :
    (∀ σ : S → A, policyValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 σ =
        policyValue M γ hM hγ0 hγ1 (admissibleRenaming P a₀ σ)) ∧
    (∀ π : S → A, (∀ s, π s ∈ P.actions s) →
      policyValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 π =
        policyValue M γ hM hγ0 hγ1 π) ∧
    (∀ s, IsGreatest {x | ∃ π : S → A, (∀ s, π s ∈ P.actions s) ∧
        policyValue M γ hM hγ0 hγ1 π s = x}
      (optimalValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 s)) ∧
    (∃ π : S → A, (∀ s, π s ∈ P.actions s) ∧ policyValue M γ hM hγ0 hγ1 π =
      optimalValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1) ∧
    (∀ σ : S → A, ∀ s,
      switchGain (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ s =
        switchGain M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ) s) ∧
    (∀ π : S → A, (∀ s, π s ∈ P.actions s) → ∀ s,
      switchGain (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q π s =
        switchGain M γ hM hγ0 hγ1 P π s) ∧
    (∀ σ σ' : S → A,
      (IsHowardSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ σ' →
        IsHowardSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ)
          (admissibleRenaming P a₀ σ')) ∧
      (IsSimplexSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ σ' →
        IsSimplexSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ)
          (admissibleRenaming P a₀ σ'))) ∧
    (∀ π π' : S → A, (∀ s, π s ∈ P.actions s) →
      (IsHowardSwitch M γ hM hγ0 hγ1 P π π' →
        IsHowardSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q π π') ∧
      (IsSimplexSwitch M γ hM hγ0 hγ1 P π π' →
        IsSimplexSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q π π')) ∧
    (∀ σ : ℕ → S → A,
      ((∀ t, IsHowardSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q
          (σ t) (σ (t + 1))) →
        ∀ t, IsHowardSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ (σ t))
          (admissibleRenaming P a₀ (σ (t + 1)))) ∧
      ((∀ t, IsSimplexSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q
          (σ t) (σ (t + 1))) →
        ∀ t, IsSimplexSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ (σ t))
          (admissibleRenaming P a₀ (σ (t + 1))))) := by
  have hV := policyValue_withCopies hM hγ0 hγ1 P a₀
  have hadm : ∀ π : S → A, (∀ s, π s ∈ P.actions s) →
      policyValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 π =
        policyValue M γ hM hγ0 hγ1 π := fun π hπ => by
    rw [hV, admissibleRenaming_of_mem a₀ hπ]
  have hgain : ∀ σ : S → A, ∀ s,
      switchGain (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ s =
        switchGain M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ) s := fun σ s => by
    rw [switchGain, switchGain, hV, sup'_withCopies hQ ha₀]
  have hgain' : ∀ π : S → A, (∀ s, π s ∈ P.actions s) → ∀ s,
      switchGain (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q π s =
        switchGain M γ hM hγ0 hγ1 P π s := fun π hπ s => by
    rw [hgain, admissibleRenaming_of_mem a₀ hπ]
  -- steps of the copied model rename into steps of the original model
  have hstep : ∀ σ σ' : S → A,
      (IsHowardSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ σ' →
        IsHowardSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ)
          (admissibleRenaming P a₀ σ')) ∧
      (IsSimplexSwitch (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 Q σ σ' →
        IsSimplexSwitch M γ hM hγ0 hγ1 P (admissibleRenaming P a₀ σ)
          (admissibleRenaming P a₀ σ')) := by
    intro σ σ'
    have hren : ∀ s, σ' s = σ s → admissibleRenaming P a₀ σ' s = admissibleRenaming P a₀ σ s :=
      fun s h => by
        change (if σ' s ∈ P.actions s then σ' s else a₀ s) =
          (if σ s ∈ P.actions s then σ s else a₀ s)
        rw [h]
    refine ⟨fun h s => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := h s
      rw [hgain σ] at h1 h2
      refine ⟨fun hs => ⟨admissibleRenaming_mem ha₀ σ' s, ?_⟩, fun hs => hren s (h2 hs)⟩
      have := (h1 hs).2
      rw [hV, sup'_withCopies hQ ha₀] at this
      exact this
    · rintro ⟨s₀, hpos, hmax, -, hq, hrest⟩
      refine ⟨s₀, by rwa [← hgain σ], fun s => by rw [← hgain σ, ← hgain σ]; exact hmax s,
        admissibleRenaming_mem ha₀ σ' s₀, ?_, fun s hs => hren s (hrest s hs)⟩
      rw [hV, sup'_withCopies hQ ha₀] at hq
      exact hq
  -- the optimal value of the copied model is the value of a renamed greedy policy
  set g := greedy (withCopies M P a₀) γ
    (optimalValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1)
  have hopt : policyValue M γ hM hγ0 hγ1 (admissibleRenaming P a₀ g) =
      optimalValue (withCopies M P a₀) γ (withCopies_stochastic hM P a₀) hγ0 hγ1 := by
    rw [← hV, policyValue_greedy]
  refine ⟨hV, hadm, fun s => ⟨⟨_, admissibleRenaming_mem ha₀ g, by rw [hopt]⟩, ?_⟩,
    ⟨_, admissibleRenaming_mem ha₀ g, hopt⟩, hgain, hgain', hstep, fun π π' hπ => ⟨?_, ?_⟩,
    fun σ => ⟨fun h t => (hstep _ _).1 (h t), fun h t => (hstep _ _).2 (h t)⟩⟩
  · rintro _ ⟨π, hπ, rfl⟩
    rw [← hadm π hπ]
    exact policyValue_le_optimalValue (withCopies_stochastic hM P a₀) hγ0 hγ1 π s
  · -- a Howard step of the original model
    intro h s
    obtain ⟨h1, h2⟩ := h s
    rw [← hgain' π hπ] at h1 h2
    refine ⟨fun hs => ⟨by rw [hQ]; exact mem_univ _, ?_⟩, h2⟩
    obtain ⟨hmem, hq⟩ := h1 hs
    rw [hadm π hπ, sup'_withCopies hQ ha₀]
    change qValue M γ _ s (if π' s ∈ P.actions s then π' s else a₀ s) = _
    rw [ite_eq_left hmem]
    exact hq
  · -- a simplex step of the original model
    rintro ⟨s₀, hpos, hmax, hmem, hq, hrest⟩
    refine ⟨s₀, by rwa [hgain' π hπ], fun s => by rw [hgain' π hπ, hgain' π hπ]; exact hmax s,
      by rw [hQ]; exact mem_univ _, ?_, hrest⟩
    rw [hadm π hπ, sup'_withCopies hQ ha₀]
    change qValue M γ _ s₀ (if π' s₀ ∈ P.actions s₀ then π' s₀ else a₀ s₀) = _
    rw [ite_eq_left hmem]
    exact hq

/-- **For nonempty finite admissible sets $A(s)$ and $a_0(s) \in A(s)$, the pairs of a state and an
action of the copied model fall into $\sum_s |A(s)|$ classes of copies, and the pairs of a class
have the same action value for every value function.** Let $M$ be a Markov decision process with
finitely many states and actions, real rewards $R(s, a)$ and real transition numbers $P(s, a, s')$,
let $\gamma$ be a real number, let each state $s$ have a nonempty finite set $A(s)$ of admissible
actions, and let $a_0(s) \in A(s)$ at every state $s$. The pair $(s, a)$ copies the pair
$(s, \tilde a)$, where $\tilde a = a$ if $a \in A(s)$ and $\tilde a = a_0(s)$ otherwise. Then:

1. for every real function $V$ of the states, the action value
   $R(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$ of $(s, a)$ in the copied model is that of
   $(s, \tilde a)$ in $M$;
2. the number of different pairs $(s, \tilde a)$, over all states $s$ and all actions $a$, is
   $\sum_s |A(s)|$, the number of admissible pairs of $M$.

Source: derived here, with its proof, for the admissible action sets of B. Scherrer, *Improved and
generalized upper bounds on the complexity of policy iteration*, Mathematics of Operations Research
(2016). -/
theorem withCopies_classes [Fintype A] [DecidableEq S] [DecidableEq A] (M : MDP S A ℝ) (γ : ℝ)
    (P : UCT.Menu S A) {a₀ : S → A} (ha₀ : ∀ s, a₀ s ∈ P.actions s) :
    (∀ (V : S → ℝ) (s : S) (a : A), qValue (withCopies M P a₀) γ V s a =
      qValue M γ V s (if a ∈ P.actions s then a else a₀ s)) ∧
    ((univ : Finset (S × A)).image fun x : S × A =>
      (x.1, if x.2 ∈ P.actions x.1 then x.2 else a₀ x.1)).card = ∑ s, (P.actions s).card := by
  refine ⟨fun V s a => rfl, ?_⟩
  have h : ((univ : Finset (S × A)).image fun x : S × A =>
      (x.1, if x.2 ∈ P.actions x.1 then x.2 else a₀ x.1)) =
      (univ.sigma fun s => P.actions s).map (Equiv.sigmaEquivProd S A).toEmbedding := by
    ext ⟨s, a⟩
    simp only [mem_image, mem_univ, true_and, Prod.mk.injEq, Prod.exists, mem_map_equiv,
      mem_sigma]
    constructor
    · rintro ⟨s', a', rfl, rfl⟩
      split_ifs with h
      · exact h
      · exact ha₀ s'
    · intro h
      exact ⟨s, a, rfl, ite_eq_left h⟩
  rw [h, card_map, card_sigma]

end Cslib.Algorithms.Lean.MarkovDecision
