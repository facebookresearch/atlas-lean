/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Interrupting an option when switching is worth more

An agent can act through options: plans with their own action in each state and their own
probability of ending, for instance a plan that walks to the kitchen. Halfway, another option may
have become better. May the agent drop the current option at once, or can this lower its value?

**Setting.** A decision process with a finite set of states, rewards $r(s, a)$, transition
probabilities $P(s, a, s')$ that sum to $1$ over $s'$, and a discount $0 \le \gamma < 1$. A finite
set of options: option $o$ has an action $\pi_o(s)$ in each state and a probability
$\beta_o(s) \in [0, 1]$ of ending on arrival at $s$; a rule $\mu$ says which option $\mu(s)$ to
start in state $s$. The execution runs on pairs $(s, o)$ of a state and the option in force: it
plays $\pi_o(s)$, receives $r(s, \pi_o(s))$, moves to $s'$ with probability $P(s, \pi_o(s), s')$,
and then ends $o$ with probability $\beta_o(s')$ and starts $\mu(s')$, or goes on with $o$. Its
value is $U(s, o)$, and $V(s) = U(s, \mu(s))$ is the value of starting in $s$.

* `execKernel`: the transition probabilities of the execution between pairs.
* `execReward`: the reward $r(s, \pi_o(s))$ of the pair $(s, o)$.
* `execKernel_mem`: these transition probabilities are nonnegative and sum to $1$.
* `optionValue`: the values $U$ of the execution, for $0 \le \gamma < 1$.
* `interruptAt`: the ending probabilities after an interruption on a set $D$ of pairs, $1$ on $D$
  and unchanged elsewhere.
* `execBellman`: the one-step operator of the execution.
* `restrictMDP`: the decision process whose actions are the options, with the action $\pi_o(s)$
  for the option $o$ in state $s$.
* `restrictMDP_stochastic`: its transition probabilities sum to $1$.
* `optionValue_eq`: for $0 \le \gamma < 1$, $U$ is the only solution of the one-step equations of
  the execution.
* `optionValue_le_interruptAt`: for $0 \le \gamma < 1$ and every set $D$ of pairs with
  $U(s, o) \le V(s)$, ending the option surely on arrival at a pair of $D$ lowers no value $U$ or
  $V$, and it raises $U(s, o)$ when $\gamma > 0$ and the first step from $(s, o)$ reaches with
  positive probability a pair $(s', o)$ of $D$ with $U(s', o) < V(s')$ and $\beta_o(s') < 1$.
* `execBellman_le_of_switch_when_better`: for $\gamma \ge 0$ and values held fixed, ending
  exactly where the restart is worth more gives the largest one-step value among all ending
  probabilities.
* `optionValue_le_optimalValue_restrictMDP`: for $0 \le \gamma < 1$ and a nonempty set of
  options, every execution, with any ending probabilities and any rule, is worth at most the
  optimal value $V^*_O$ of the decision process whose actions are the options, and ending at
  every step with a greedy rule attains it.
* `optimalValue_restrictMDP_le`: for $0 \le \gamma < 1$ and nonempty sets of actions and options,
  $V^*_O \le V^*$, with equality exactly when in every state some option proposes an action that
  is optimal for the full process.

**Reading.** An option need not be run to its end: ending it on arrival wherever the restart is
worth at least as much as going on lowers no value, as long as these comparisons use the true values
of the execution. Three states $0, 1, 2$ on a line, the actions move right (from $2$ the agent stays
at $2$) and stay, the reward is $1$ for staying at $1$ and $0$ otherwise. The option walk moves
right and the option earn stays, and neither ends by itself; the rule starts walk at $0$ and $2$ and
earn at $1$; $\gamma = 1/2$. Without interruption the agent walks from $0$ past $1$:
$U(0, \mathrm{walk}) = 0$, while $V(1) = U(1, \mathrm{earn}) = 2$. Ending walk on arrival at $1$
gives $U'(0, \mathrm{walk}) = 1$. With wrong values an interruption can hurt: if the rule starts
walk at $1$, then going on with earn at $1$ is worth $2$ and the restart $0$, and ending earn on
arrival at $1$ lowers $U(1, \mathrm{earn})$ from $2$ to $1$. After an interruption the values
change, and the pairs where going on is worth at most the restart may be other ones; the result can
then be applied again. Ending at every step is switching freely at every step; with a greedy rule it
attains the optimal value of the decision process whose actions are the options, so an execution
that keeps its options longer is worth at most as much. With free switching at every step a set of
options is only a restriction of the actions; what options save is the number of decisions (not
formalized). Not claimed: that ending where the restart is worth more is best among all ending
probabilities for the full value (after an interruption the values change), a price for switching,
learned values, and options that depend on the history of their run.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley
  (1994) (not read; unverified).
* R. Bellman, *Dynamic Programming*, Princeton University Press (1957) (not read; unverified).
* R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: a framework for temporal
  abstraction in reinforcement learning*, Artificial Intelligence 112 (1999), 181–211 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.InterruptedOptions

open Finset Matrix

variable {S A O : Type*}

/-- **The reward of a pair of a state and an option.** For a decision process with states $S$,
actions $A$ and rewards $r(s, a)$, and options $o$ with an action $\pi_o(s)$ in each state $s$, the
pair $(s, o)$ receives the reward $r(s, \pi_o(s))$.

Source: introduced here. -/
def execReward (M : MDP S A ℝ) (π : O → S → A) : S × O → ℝ :=
  fun p => M.reward p.1 (π p.2 p.1)

/-- **The decision process whose actions are the options.** For a decision process with states
$S$, actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s')$, and a set $O$ of
options, where option $o$ has an action $\pi_o(s)$ in each state $s$, this is the decision process
with the same states, the options as actions, the rewards $r(s, \pi_o(s))$ and the transition
probabilities $P(s, \pi_o(s), s')$: in each state only the actions proposed by the options are
available.

Source: introduced here. -/
def restrictMDP (M : MDP S A ℝ) (π : O → S → A) : MDP S O ℝ where
  reward s o := M.reward s (π o s)
  prob s o s' := M.prob s (π o s) s'

open Classical in
/-- **Ending probabilities after an interruption.** For a set of states $S$, a set of options
$O$, ending probabilities $\beta_o(s) \in [0, 1]$ and a set $D$ of pairs $(s, o)$, the new ending
probabilities are $\beta'_o(s) = 1$ for $(s, o) \in D$ and $\beta'_o(s) = \beta_o(s)$ otherwise: the
option $o$ ends surely on arrival at $s$ when $(s, o) \in D$.

Source: introduced here. -/
noncomputable def interruptAt (β : O → S → unitInterval) (D : Set (S × O)) :
    O → S → unitInterval :=
  fun o s => if (s, o) ∈ D then 1 else β o s

section Kernel

variable [DecidableEq O]

/-- **The transition probabilities of the execution of options.** Let a decision process have a
set of states $S$, actions $A$ and transition probabilities $P(s, a, s')$, let $O$ be a set of
options, where option $o$ has an action $\pi_o(s)$ in each state $s$ and a probability
$\beta_o(s) \in [0, 1]$ of ending on arrival at $s$, and let $\mu$ choose an option $\mu(s)$ in
each state $s$. The execution moves from the pair $(s, o)$ to the pair $(s', o')$ with probability
$$P(s, \pi_o(s), s') \big((1 - \beta_o(s'))\,[o' = o] + \beta_o(s')\,[o' = \mu(s')]\big),$$
where $[\cdot]$ is $1$ when the condition holds and $0$ otherwise: it plays $\pi_o(s)$, and on
arrival at $s'$ the option $o$ ends with probability $\beta_o(s')$ and $\mu(s')$ starts, or $o$
goes on. When $\mu(s') = o$ the two terms add up to $P(s, \pi_o(s), s')$.

Source: introduced here. -/
def execKernel (M : MDP S A ℝ) (π : O → S → A) (β : O → S → unitInterval) (μ : S → O) :
    Matrix (S × O) (S × O) ℝ :=
  fun p q => M.prob p.1 (π p.2 p.1) q.1 *
    ((1 - (β p.2 q.1 : ℝ)) * (if q.2 = p.2 then 1 else 0) +
      (β p.2 q.1 : ℝ) * (if q.2 = μ q.1 then 1 else 0))

end Kernel

variable {M : MDP S A ℝ} {γ : ℝ}

variable [Fintype S]

-- The restricted process of a stochastic process is stochastic.
theorem restrictMDP_stochastic (hM : M.Stochastic) (π : O → S → A) :
    (restrictMDP M π).Stochastic :=
  ⟨fun s o s' => hM.1 s (π o s) s', fun s o => hM.2 s (π o s)⟩

variable [Fintype O] [DecidableEq O]

-- One step of the execution averages a function of the next pair over the next state.
private theorem sum_execKernel_mul (M : MDP S A ℝ) (π : O → S → A) (β : O → S → unitInterval)
    (μ : S → O) (W : S × O → ℝ) (s : S) (o : O) :
    ∑ q, execKernel M π β μ (s, o) q * W q = ∑ s', M.prob s (π o s) s' *
      ((1 - (β o s' : ℝ)) * W (s', o) + (β o s' : ℝ) * W (s', μ s')) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s' _ => ?_
  simp only [execKernel, mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp [Finset.sum_ite_eq']

/-- **The one-step operator of the execution of options.** Let a decision process have a finite
set of states $S$, actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s')$, let
$\gamma$ be a real number, let $O$ be a finite set of options, where option $o$ has an action
$\pi_o(s)$ in each state $s$ and an ending probability $\beta_o(s) \in [0, 1]$, and let $\mu$
choose an option $\mu(s)$ in each state $s$. For a real function $W$ on the pairs $(s, o)$,
$$(T W)(s, o) = r(s, \pi_o(s)) + \gamma \sum_{(s', o')} K((s, o), (s', o'))\, W(s', o'),$$
where $K((s, o), (s', o')) = P(s, \pi_o(s), s')((1 - \beta_o(s'))[o' = o]
+ \beta_o(s')[o' = \mu(s')])$ and $[\cdot]$ is $1$ when the condition holds and $0$ otherwise.

Source: introduced here. -/
def execBellman (M : MDP S A ℝ) (γ : ℝ) (π : O → S → A) (β : O → S → unitInterval) (μ : S → O)
    (W : S × O → ℝ) : S × O → ℝ :=
  fun p => execReward M π p + γ * ∑ q, execKernel M π β μ p q * W q

-- The one-step operator in terms of the next states.
private theorem execBellman_apply (π : O → S → A) (β : O → S → unitInterval) (μ : S → O)
    (W : S × O → ℝ) (s : S) (o : O) :
    execBellman M γ π β μ W (s, o) = M.reward s (π o s) + γ * ∑ s', M.prob s (π o s) s' *
      ((1 - (β o s' : ℝ)) * W (s', o) + (β o s' : ℝ) * W (s', μ s')) := by
  rw [execBellman, sum_execKernel_mul]
  rfl

-- The one-step operator is monotone.
private theorem execBellman_mono (hP : ∀ s a s', 0 ≤ M.prob s a s') (hγ0 : 0 ≤ γ)
    (π : O → S → A) (β : O → S → unitInterval) (μ : S → O) {W W' : S × O → ℝ}
    (h : ∀ p, W p ≤ W' p) (p : S × O) : execBellman M γ π β μ W p ≤ execBellman M γ π β μ W' p := by
  obtain ⟨s, o⟩ := p
  rw [execBellman_apply, execBellman_apply]
  gcongr with s' _
  · exact hP _ _ _
  · have := unitInterval.le_one (β o s')
    linarith
  · exact h _
  · exact unitInterval.nonneg _
  · exact h _

open Classical in
-- Interrupting on `D` adds the gains of switching on `D` to the one-step operator.
private theorem execBellman_interruptAt (π : O → S → A) (β : O → S → unitInterval) (μ : S → O)
    (D : Set (S × O)) (W : S × O → ℝ) (s : S) (o : O) :
    execBellman M γ π (interruptAt β D) μ W (s, o) = execBellman M γ π β μ W (s, o) +
      γ * ∑ s', M.prob s (π o s) s' *
        (if (s', o) ∈ D then (1 - (β o s' : ℝ)) * (W (s', μ s') - W (s', o)) else 0) := by
  rw [execBellman_apply, execBellman_apply, add_assoc, ← mul_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun s' _ => ?_
  simp only [interruptAt]
  split_ifs <;> push_cast <;> ring

/-- **For $\gamma \ge 0$ and values held fixed, ending an option exactly where the restart is
worth more gives the largest one-step value of the execution among all ending probabilities.**
Let a decision process have a finite set of states $S$, actions $A$, rewards $r(s, a)$ and
transition probabilities $P(s, a, s') \ge 0$, and let $\gamma \ge 0$. Let $O$ be a finite set of
options, where option $o$ has an action $\pi_o(s)$ in each state $s$, let $\mu$ choose an option
$\mu(s)$ in each state $s$, and let $W$ be a real function on the pairs $(s, o)$, for instance the
values of an execution. For ending probabilities $\beta_o(s) \in [0, 1]$ let
$$(T_\beta W)(s, o) = r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s') \big((1 - \beta_o(s'))
W(s', o) + \beta_o(s') W(s', \mu(s'))\big).$$
Let $\beta^*_o(s) \in [0, 1]$ satisfy $\beta^*_o(s) = 1$ whenever $W(s, o) < W(s, \mu(s))$ and
$\beta^*_o(s) = 0$ whenever $W(s, \mu(s)) < W(s, o)$, with any value at ties. Then

1. $(T_\beta W)(s, o) \le (T_{\beta^*} W)(s, o)$ for all ending probabilities $\beta$ with values
   in $[0, 1]$ and every pair $(s, o)$;
2. $(T_{\beta^*} W)(s, o) = r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s')
   \max(W(s', o), W(s', \mu(s')))$ for every pair $(s, o)$.

This compares one step with $W$ held fixed.

Source: derived here. -/
theorem execBellman_le_of_switch_when_better (hP : ∀ s a s', 0 ≤ M.prob s a s') (hγ0 : 0 ≤ γ)
    (π : O → S → A) (μ : S → O) (W : S × O → ℝ) (β β' : O → S → unitInterval)
    (h1 : ∀ o s, W (s, o) < W (s, μ s) → β' o s = 1)
    (h0 : ∀ o s, W (s, μ s) < W (s, o) → β' o s = 0) :
    (∀ p, execBellman M γ π β μ W p ≤ execBellman M γ π β' μ W p) ∧
    ∀ s o, execBellman M γ π β' μ W (s, o) = M.reward s (π o s) +
      γ * ∑ s', M.prob s (π o s) s' * max (W (s', o)) (W (s', μ s')) := by
  have hmax : ∀ o s', (1 - (β' o s' : ℝ)) * W (s', o) + (β' o s' : ℝ) * W (s', μ s') =
      max (W (s', o)) (W (s', μ s')) := by
    intro o s'
    rcases lt_trichotomy (W (s', o)) (W (s', μ s')) with h | h | h
    · rw [h1 o s' h, max_eq_right h.le]
      push_cast
      ring
    · rw [h, max_self]
      ring
    · rw [h0 o s' h, max_eq_left h.le]
      push_cast
      ring
  have heq : ∀ s o, execBellman M γ π β' μ W (s, o) = M.reward s (π o s) +
      γ * ∑ s', M.prob s (π o s) s' * max (W (s', o)) (W (s', μ s')) := by
    intro s o
    rw [execBellman_apply]
    simp only [hmax]
  refine ⟨fun ⟨s, o⟩ => ?_, heq⟩
  rw [heq, execBellman_apply]
  gcongr with s' _
  · exact hP _ _ _
  · have h1' := unitInterval.nonneg (β o s')
    have h2' := unitInterval.le_one (β o s')
    rcases le_total (W (s', o)) (W (s', μ s')) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

variable [DecidableEq S]

-- The execution kernel of a stochastic process is row-stochastic.
theorem execKernel_mem (hM : M.Stochastic) (π : O → S → A)
    (β : O → S → unitInterval) (μ : S → O) : execKernel M π β μ ∈ rowStochastic ℝ (S × O) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun p q => ?_, fun p => ?_⟩
  · have h1 := unitInterval.nonneg (β p.2 q.1)
    have h2 := unitInterval.le_one (β p.2 q.1)
    refine mul_nonneg (hM.1 _ _ _) (add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg h1 ?_))
      <;> split_ifs <;> norm_num
  · have h := sum_execKernel_mul M π β μ (fun _ => 1) p.1 p.2
    simp only [mul_one, sub_add_cancel] at h
    rw [show (fun q => execKernel M π β μ p q) = fun q => execKernel M π β μ (p.1, p.2) q from rfl]
    simpa [hM.2] using h

/-- **The values of the execution of options.** Let a decision process have a finite set of
states $S$, actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. Let $O$ be a finite set of options, where
option $o$ has an action $\pi_o(s)$ in each state $s$ and a probability $\beta_o(s) \in [0, 1]$ of
ending on arrival at $s$, and let $\mu$ choose an option $\mu(s)$ in each state $s$. The execution
runs on the pairs $(s, o)$: it receives $r(s, \pi_o(s))$, moves to $s'$ with probability
$P(s, \pi_o(s), s')$, and then ends $o$ with probability $\beta_o(s')$ and starts $\mu(s')$, or goes
on with $o$. Its value $U(s, o)$ is the value with discount $\gamma$ of this Markov reward process
on pairs: the unique function with
$$U(s, o) = r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s') \big((1 - \beta_o(s')) U(s', o)
  + \beta_o(s') U(s', \mu(s'))\big).$$
The value of starting in $s$ is $V(s) = U(s, \mu(s))$.

Source: introduced here. Background: R. S. Sutton, D. Precup and S. Singh, *Between MDPs and
semi-MDPs: a framework for temporal abstraction in reinforcement learning*, Artificial
Intelligence 112 (1999), 181–211 (not read; unverified). -/
noncomputable def optionValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : O → S → A) (β : O → S → unitInterval) (μ : S → O) : S × O → ℝ :=
  Simplex.mrpValue (execKernel M π β μ) (execKernel_mem hM π β μ) hγ0 hγ1 (execReward M π)

/-- **For $0 \le \gamma < 1$, the values of the execution of options are the only solution of its
one-step equations.** Let a decision process have a finite set of states $S$, actions $A$, rewards
$r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') = 1$, and let
$0 \le \gamma < 1$. Let $O$ be a finite set of options, where option $o$ has an action $\pi_o(s)$ in
each state $s$ and a probability $\beta_o(s) \in [0, 1]$ of ending on arrival at $s$, and let $\mu$
choose an option $\mu(s)$ in each state $s$. The execution runs on the pairs $(s, o)$: it receives
$r(s, \pi_o(s))$, moves to $s'$ with probability $P(s, \pi_o(s), s')$, and then ends $o$ with
probability $\beta_o(s')$ and starts $\mu(s')$, or goes on with $o$; let $U(s, o)$ be its value with
discount $\gamma$, the value of this Markov reward process on pairs, and $V(s) = U(s, \mu(s))$. Then

1. for all $s$ and $o$,
   $$U(s, o) = r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s') \big((1 - \beta_o(s'))
   U(s', o) + \beta_o(s') U(s', \mu(s'))\big);$$
2. every real function $W$ on the pairs that satisfies the same equations for all $s$ and $o$ is
   equal to $U$.

Source: derived here, except that items 1 and 2 are, for the Markov reward process on the pairs (a
decision process with one action), the facts that the value of a policy satisfies its Bellman
equation and is its only solution: Puterman, *Markov Decision Processes*, Section 6.3; Bellman 1957
(not read; unverified). -/
theorem optionValue_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : O → S → A)
    (β : O → S → unitInterval) (μ : S → O) :
    (∀ s o, optionValue M γ hM hγ0 hγ1 π β μ (s, o) = M.reward s (π o s) +
      γ * ∑ s', M.prob s (π o s) s' *
        ((1 - (β o s' : ℝ)) * optionValue M γ hM hγ0 hγ1 π β μ (s', o) +
          (β o s' : ℝ) * optionValue M γ hM hγ0 hγ1 π β μ (s', μ s'))) ∧
    ∀ W : S × O → ℝ, (∀ s o, W (s, o) = M.reward s (π o s) +
      γ * ∑ s', M.prob s (π o s) s' *
        ((1 - (β o s' : ℝ)) * W (s', o) + (β o s' : ℝ) * W (s', μ s'))) →
      W = optionValue M γ hM hγ0 hγ1 π β μ := by
  refine ⟨fun s o => ?_, fun W hW => ?_⟩
  · rw [optionValue, Simplex.mrpValue_eq, sum_execKernel_mul]
    rfl
  · refine Simplex.eq_mrpValue _ hγ0 hγ1 fun p => ?_
    rw [sum_execKernel_mul]
    exact hW p.1 p.2

-- The value satisfies its one-step equation in the form of the one-step operator.
private theorem optionValue_eq_execBellman (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : O → S → A) (β : O → S → unitInterval) (μ : S → O) (p : S × O) :
    optionValue M γ hM hγ0 hγ1 π β μ p =
      execBellman M γ π β μ (optionValue M γ hM hγ0 hγ1 π β μ) p :=
  Simplex.mrpValue_eq _ hγ0 hγ1 _ p

/-- **For $0 \le \gamma < 1$, ending an option on arrival at any set of pairs where going on is
worth at most the restart lowers no value, and it raises the value $U(s, o)$ when $\gamma > 0$ and
the first step from $(s, o)$ reaches with positive probability a pair of the set where going on is
worth strictly less and the option does not end surely.** Let a decision process have a finite set
of states $S$, actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. Let $O$ be a finite set of options, where
option $o$ has an action $\pi_o(s)$ in each state $s$ and a probability $\beta_o(s) \in [0, 1]$ of
ending on arrival at $s$, and let $\mu$ choose an option $\mu(s)$ in each state $s$. The execution
runs on the pairs $(s, o)$: it receives $r(s, \pi_o(s))$, moves to $s'$ with probability
$P(s, \pi_o(s), s')$, and then ends $o$ with probability $\beta_o(s')$ and starts $\mu(s')$, or goes
on with $o$; let $U(s, o)$ be its value with discount $\gamma$, the value of this Markov reward
process on pairs, and $V(s) = U(s, \mu(s))$. Let $D$ be a set of pairs with $U(s, o) \le V(s)$ for
every $(s, o) \in D$; the pairs $(s, \mu(s))$ may lie in $D$, where ending and restarting the same
option changes nothing. Let $U'$ be the value of the execution with the ending probabilities
$\beta'_o(s) = 1$ for $(s, o) \in D$ and $\beta'_o(s) = \beta_o(s)$ otherwise, and
$V'(s) = U'(s, \mu(s))$. Then

1. $U(s, o) \le U'(s, o)$ for every pair $(s, o)$, so $V(s) \le V'(s)$ for every state $s$;
2. if $\gamma > 0$, $P(s, \pi_o(s), s') > 0$, $(s', o) \in D$, $U(s', o) < V(s')$ and
   $\beta_o(s') < 1$, then $U(s, o) < U'(s, o)$.

The set $D$ is chosen with the values $U$ before the change; for $U'$ the pairs where going on is
worth at most the restart may be other ones, and the same statement applies to $U'$ again.

Source: derived here, except that for $\beta_o \equiv 0$ and $D$ the set of pairs with
$U(s, o) < V(s)$, item 1 follows, by one step of the execution, from the policy improvement theorem
for the decision process whose states are the pairs $(s, o)$ on arrival at $s$ and whose two actions
are going on with $o$ and switching to $\mu(s)$; there $U(s, o)$ is the value of going on under the
policy that always goes on, $V(s)$ is the value of switching, and the improved policy switches
exactly on $D$: Puterman, *Markov Decision Processes*, Theorems 6.4.1 and 6.4.2 (not read;
unverified). -/
theorem optionValue_le_interruptAt (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : O → S → A) (β : O → S → unitInterval) (μ : S → O) (D : Set (S × O))
    (hD : ∀ p ∈ D,
      optionValue M γ hM hγ0 hγ1 π β μ p ≤ optionValue M γ hM hγ0 hγ1 π β μ (p.1, μ p.1)) :
    (∀ p, optionValue M γ hM hγ0 hγ1 π β μ p ≤ optionValue M γ hM hγ0 hγ1 π (interruptAt β D) μ p) ∧
    (∀ s o s', 0 < γ → 0 < M.prob s (π o s) s' → (s', o) ∈ D →
      optionValue M γ hM hγ0 hγ1 π β μ (s', o) < optionValue M γ hM hγ0 hγ1 π β μ (s', μ s') →
      (β o s' : ℝ) < 1 →
      optionValue M γ hM hγ0 hγ1 π β μ (s, o) <
        optionValue M γ hM hγ0 hγ1 π (interruptAt β D) μ (s, o)) := by
  classical
  set U := optionValue M γ hM hγ0 hγ1 π β μ with hUdef
  set U' := optionValue M γ hM hγ0 hγ1 π (interruptAt β D) μ with hU'def
  -- every gain of switching on `D` is nonnegative
  have hterm : ∀ s o s', 0 ≤ M.prob s (π o s) s' *
      (if (s', o) ∈ D then (1 - (β o s' : ℝ)) * (U (s', μ s') - U (s', o)) else 0) := by
    intro s o s'
    refine mul_nonneg (hM.1 _ _ _) ?_
    split_ifs with h
    · have := unitInterval.le_one (β o s')
      exact mul_nonneg (by linarith) (by linarith [hD _ h])
    · exact le_rfl
  have hstep : ∀ p, U p ≤ execBellman M γ π (interruptAt β D) μ U p := by
    rintro ⟨s, o⟩
    rw [execBellman_interruptAt, ← optionValue_eq_execBellman]
    have := mul_nonneg hγ0 (sum_nonneg (s := univ) fun s' _ => hterm s o s')
    linarith
  have hle : ∀ p, U p ≤ U' p := fun p =>
    Simplex.le_mrpValue (execKernel_mem hM π (interruptAt β D) μ) hγ0 hγ1 (fun q => hstep q) p
  refine ⟨hle, fun s o s' hγ hp hs'D hlt hβ => ?_⟩
  have hpos : 0 < M.prob s (π o s) s' *
      (if (s', o) ∈ D then (1 - (β o s' : ℝ)) * (U (s', μ s') - U (s', o)) else 0) := by
    rw [ite_eq_left hs'D]
    exact mul_pos hp (mul_pos (by linarith) (by linarith))
  have hsum := single_le_sum (fun s'' _ => hterm s o s'') (mem_univ s')
  calc U (s, o) < U (s, o) + γ * ∑ s'', M.prob s (π o s) s'' *
        (if (s'', o) ∈ D then (1 - (β o s'' : ℝ)) * (U (s'', μ s'') - U (s'', o)) else 0) := by
        have := mul_pos hγ (hpos.trans_le hsum)
        linarith
    _ = execBellman M γ π (interruptAt β D) μ U (s, o) := by
        rw [execBellman_interruptAt, ← optionValue_eq_execBellman]
    _ ≤ execBellman M γ π (interruptAt β D) μ U' (s, o) :=
        execBellman_mono hM.1 hγ0 π _ μ hle _
    _ = U' (s, o) := (optionValue_eq_execBellman hM hγ0 hγ1 π _ μ _).symm

/-- **For $0 \le \gamma < 1$ and a nonempty finite set of options, every execution of the options
is worth at most the optimal value of the decision process whose actions are the options, and
ending at every step with a greedy rule attains it.** Let a decision process have a finite set of
states $S$, actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. Let $O$ be a nonempty finite set of
options, where option $o$ has an action $\pi_o(s)$ in each state $s$. Let $V^*_O$ be the optimal
value with discount $\gamma$ of the decision process with the same states, the options as
actions, the rewards $r(s, \pi_o(s))$ and the transition probabilities $P(s, \pi_o(s), s')$. For
ending probabilities $\beta_o(s) \in [0, 1]$ and a rule $\mu$ choosing an option $\mu(s)$ in each
state, let $U_{\beta, \mu}(s, o)$ be the value with discount $\gamma$ of the execution, which on
the pair $(s, o)$ receives $r(s, \pi_o(s))$, moves to $s'$ with probability $P(s, \pi_o(s), s')$,
and then ends $o$ with probability $\beta_o(s')$ and starts $\mu(s')$, or goes on with $o$. Then

1. $U_{\beta, \mu}(s, o) \le V^*_O(s)$ for all such $\beta$ and $\mu$, every state $s$ and every
   option $o$;
2. if $\beta_o(s) = 1$ for all $o$ and $s$, and $\mu^*(s)$ is an option maximizing
   $r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s') V^*_O(s')$ over $o$ (one fixed by choice
   at ties), then $U_{\beta, \mu^*}(s, \mu^*(s)) = V^*_O(s)$ for every state $s$.

Source: derived here, except that for $\beta_o \equiv 1$, where the execution follows the rule
$\mu$ in the decision process whose actions are the options, item 1 at $o = \mu(s)$ is the fact
that no policy beats the optimal value, and item 2 the fact that a policy greedy for the optimal
value attains it: Puterman, *Markov Decision Processes*, Section 6.3; Bellman 1957 (not read;
unverified). -/
theorem optionValue_le_optimalValue_restrictMDP [Nonempty O] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : O → S → A) :
    (∀ (β : O → S → unitInterval) (μ : S → O) s o, optionValue M γ hM hγ0 hγ1 π β μ (s, o) ≤
      optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1 s) ∧
    ∀ s, optionValue M γ hM hγ0 hγ1 π (fun _ _ => 1)
        (greedy (restrictMDP M π) γ
          (optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1))
        (s, greedy (restrictMDP M π) γ
          (optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1) s) =
      optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1 s := by
  set VO := optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1 with hVO
  have hbell := bellman_optimalValue (restrictMDP_stochastic hM π) hγ0 hγ1
  rw [← hVO] at hbell
  -- averaging `VO` over the next pair is averaging it over the next state
  have havg : ∀ (β : O → S → unitInterval) (μ : S → O) s o,
      ∑ q, execKernel M π β μ (s, o) q * VO q.1 = ∑ s', M.prob s (π o s) s' * VO s' := by
    intro β μ s o
    rw [sum_execKernel_mul]
    refine sum_congr rfl fun s' _ => ?_
    ring
  refine ⟨fun β μ s o => ?_, fun s => ?_⟩
  · refine Simplex.mrpValue_le (execKernel_mem hM π β μ) hγ0 hγ1 (V := fun q => VO q.1)
      (fun p => ?_) (s, o)
    obtain ⟨s₁, o₁⟩ := p
    rw [havg]
    calc execReward M π (s₁, o₁) + γ * ∑ s', M.prob s₁ (π o₁ s₁) s' * VO s'
        = qValue (restrictMDP M π) γ VO s₁ o₁ := rfl
      _ ≤ bellman (restrictMDP M π) γ VO s₁ := Finset.le_sup' _ (mem_univ o₁)
      _ = VO s₁ := congrFun hbell s₁
  · set g := greedy (restrictMDP M π) γ VO
    have hg : ∀ s', qValue (restrictMDP M π) γ VO s' (g s') = VO s' := fun s' => by
      rw [qValue_greedy]
      exact congrFun hbell s'
    have hQ := ((optionValue_eq hM hγ0 hγ1 π (fun _ _ => 1) g).2
      (fun p => qValue (restrictMDP M π) γ VO p.1 p.2) fun s₁ o₁ => ?_)
    · rw [← hQ]
      exact hg s
    · simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, hg]
      rfl

omit [DecidableEq S] [DecidableEq O] in
/-- **For $0 \le \gamma < 1$, a nonempty finite set of actions and a nonempty finite set of
options, the optimal value of the decision process whose actions are the options is at most the
optimal value, with equality exactly when in every state some option proposes an action that is
optimal for the full process.** Let a decision process have a finite set of states $S$, a nonempty
finite set of actions $A$, rewards $r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, let $0 \le \gamma < 1$, and let $V^*$ be its optimal value with
discount $\gamma$. Let $O$ be a nonempty finite set of options, where option $o$ has an action
$\pi_o(s)$ in each state $s$, and let $V^*_O$ be the optimal value with discount $\gamma$ of the
decision process with the same states, the options as actions, the rewards $r(s, \pi_o(s))$ and
the transition probabilities $P(s, \pi_o(s), s')$. Then

1. $V^*_O(s) \le V^*(s)$ for every state $s$;
2. $V^*_O = V^*$ exactly when for every state $s$ there is an option $o$ with
   $r(s, \pi_o(s)) + \gamma \sum_{s'} P(s, \pi_o(s), s') V^*(s') = V^*(s)$.

Source: derived here, except that item 1, where $V^*_O$ is the value of the policy
$s \mapsto \pi_{\mu^*(s)}(s)$ of the full process for an option $\mu^*(s)$ maximizing the one-step
value with $V^*_O$, is the fact that no policy beats the optimal value: Puterman, *Markov Decision
Processes*, Section 6.3; Bellman 1957 (not read; unverified). -/
theorem optimalValue_restrictMDP_le [Fintype A] [Nonempty A] [Nonempty O] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : O → S → A) :
    optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1 ≤
      optimalValue M γ hM hγ0 hγ1 ∧
    (optimalValue (restrictMDP M π) γ (restrictMDP_stochastic hM π) hγ0 hγ1 =
        optimalValue M γ hM hγ0 hγ1 ↔
      ∀ s, ∃ o, qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π o s) =
        optimalValue M γ hM hγ0 hγ1 s) := by
  have hMO := restrictMDP_stochastic hM π
  set VO := optimalValue (restrictMDP M π) γ hMO hγ0 hγ1 with hVO
  set V := optimalValue M γ hM hγ0 hγ1 with hV
  have hbellO := bellman_optimalValue hMO hγ0 hγ1
  have hbell := bellman_optimalValue hM hγ0 hγ1
  rw [← hVO] at hbellO
  rw [← hV] at hbell
  refine ⟨?_, ⟨fun h s => ?_, fun h => ?_⟩⟩
  · set g := greedy (restrictMDP M π) γ VO
    have h1 : VO = policyValue (restrictMDP M π) γ hMO hγ0 hγ1 g :=
      (policyValue_greedy hMO hγ0 hγ1).symm
    have h2 : policyValue (restrictMDP M π) γ hMO hγ0 hγ1 g =
        policyValue M γ hM hγ0 hγ1 (fun s => π (g s) s) :=
      eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _
        (policyBellman_policyValue hMO hγ0 hγ1 g)
    rw [h1, h2]
    exact policyValue_le_optimalValue hM hγ0 hγ1 _
  · obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := O))
      (qValue (restrictMDP M π) γ VO s)
    refine ⟨o, ?_⟩
    have hs := congrFun hbellO s
    rw [bellman, ho] at hs
    rw [h] at hs
    exact hs
  · have hfix : bellman (restrictMDP M π) γ V = V := by
      funext s
      refine le_antisymm (Finset.sup'_le _ _ fun o _ => ?_) ?_
      · exact (Finset.le_sup' (qValue M γ V s) (mem_univ (π o s))).trans_eq (congrFun hbell s)
      · obtain ⟨o, ho⟩ := h s
        exact ho.symm.le.trans (Finset.le_sup' (qValue (restrictMDP M π) γ V s) (mem_univ o))
    exact (eq_optimalValue_of_bellman_eq hMO hγ0 hγ1 hfix).symm

end Cslib.Algorithms.Lean.MarkovDecision.InterruptedOptions
