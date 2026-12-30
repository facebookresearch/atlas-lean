/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
public import Mathlib.Data.Fintype.Option
import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A bonus for every step can keep the agent from finishing

A robot gets $1$ at the goal. To encourage it, one adds a small reward for every step, or a small
penalty to make it hurry. Adding the same constant to every reward changes no comparison of
policies when episodes never end. What does it change when they end?

The process has rewards $r(s, a)$ and transition weights $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') \le 1$; the missing mass is the probability that the episode ends. With a
discount $0 \le \gamma < 1$, $V^\pi_c$ is the value of a policy $\pi$ when $c$ is added to the
reward of every step before the end, and $L^\pi$, the discounted length of the episode, is its
value for the reward $1$ at every step before the end.

* `value_with_bonus`: $V^\pi_c = V^\pi_0 + c L^\pi$, with $1 \le L^\pi \le 1/(1 - \gamma)$, and
  $L^\pi = 1/(1 - \gamma)$ when the episode never ends under $\pi$; so a constant changes no
  comparison of policies when no episode ends.
* `optimal_with_bonus`: the optimal value is the largest of the affine functions
  $V^\pi_0 + c L^\pi$ of $c$, so it is convex in $c$; and a larger bonus never shortens the
  discounted length of the optimal episodes.
* `corridor_bonus`: in a corridor of $n$ steps to the goal, where the agent can go forward or
  wait, the best policy goes to the goal when $c < (1 - \gamma)/\gamma$ and waits for ever when
  $c > (1 - \gamma)/\gamma$, whatever $n$.
* `corridor_give_up`: in the same corridor where the agent can give up instead of waiting, with a
  penalty $c$ for every step, giving up at once is better than walking at distance $m$ exactly when
  $c(\gamma + \dots + \gamma^{m-1}) > \gamma^{m-1}$.

**Reading.** When episodes can end, a constant added to every reward is not neutral: a bonus pays
for staying alive, and a penalty pays for ending, also by failing. The threshold $(1 -
\gamma)/\gamma$ of the corridor is small for a discount close to $1$: a small bonus is then enough
to keep the agent from the goal. Nothing is claimed on learning dynamics or on the average reward.

## Implementation notes

The end of the episode is a terminal state added to the states, which makes the transitions
stochastic. Policies are deterministic, stationary and defined on the terminal state too, where
their action does not matter.

## References

* Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, online draft at
  rltheorybook.github.io, Section 1.1.1 and Lemma 2.3 (not read; unverified).
* A. Y. Ng, D. Harada and S. Russell, *Policy invariance under reward transformations: theory and
  application to reward shaping*, ICML 1999 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BonusPerStep

open Finset Filter Topology Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-- **Process with a terminal state.** Let $M$ be a Markov decision process with a finite set of
states $S$, rewards $r(s, a)$ and transition weights $P(s, a, s')$. The process with a terminal
state has the states of $S$ and one more state $e$, the end. Its rewards are $r(s, a)$ at the states
of $S$ and $0$ at $e$, and its transition probabilities are $P(s, a, s')$ between states of $S$,

$$1 - \sum_{s' \in S} P(s, a, s')$$

from $s \in S$ to $e$, and $1$ from $e$ to $e$.

Source: introduced here. -/
noncomputable def withEnd (M : MDP S A ℝ) : MDP (Option S) A ℝ where
  reward
    | none, _ => 0
    | some s, a => M.reward s a
  prob
    | none, _, none => 1
    | none, _, some _ => 0
    | some s, a, none => 1 - ∑ y, M.prob s a y
    | some s, a, some y => M.prob s a y

/-- **Rewards plus a constant.** For a Markov decision process with rewards $r(s, a)$ and transition
weights $P$, and a real number $c$, the process with the rewards $r(s, a) + c$ and the same
transition weights.

Source: introduced here as notation. -/
def addBonus (M : MDP S A ℝ) (c : ℝ) : MDP S A ℝ where
  reward s a := M.reward s a + c
  prob := M.prob

/-- **The reward one at every step.** For a Markov decision process with transition weights $P$, the
process with the reward $1$ for every state and action and the same transition weights.

Source: introduced here as notation. -/
def unitReward (M : MDP S A ℝ) : MDP S A ℝ where
  reward _ _ := 1
  prob := M.prob

/-- **With a terminal state, substochastic transitions become stochastic.** If the transition
weights $P(s, a, s')$ of a Markov decision process with a finite set of states are nonnegative with
$\sum_{s'} P(s, a, s') \le 1$, then the process with a terminal state, which sends the missing mass
$1 - \sum_{s'} P(s, a, s')$ to the end and stays at the end, has nonnegative transition
probabilities that sum to $1$.

Source: derived here. -/
theorem withEnd_stochastic {M : MDP S A ℝ} (hM : M.Substochastic) : (withEnd M).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · rcases s with _ | s <;> rcases s' with _ | y
    · exact zero_le_one
    · exact le_rfl
    · exact sub_nonneg.2 (hM.2 s a)
    · exact hM.1 s a y
  · rcases s with _ | s
    · simp [withEnd, Fintype.sum_option]
    · simp only [withEnd, Fintype.sum_option]
      ring

/-- **Discounted length of an episode.** Let $M$ be a Markov decision process with a finite set of
states, transition weights $P(s, a, s') \ge 0$ with $\sum_{s'} P(s, a, s') \le 1$, where the missing
mass is the probability that the episode ends, and let $0 \le \gamma < 1$. For a deterministic
stationary policy $\pi$, the discounted length of the episode is the value of $\pi$ with discount
$\gamma$ in the process with a terminal state when the reward of every step before the end is
$1$. Its value at the end $e$ is $0$.

Source: introduced here. -/
noncomputable def discountedLength (M : MDP S A ℝ) (hM : M.Substochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : Option S → A) : Option S → ℝ :=
  policyValue (withEnd (unitReward M)) γ (withEnd_stochastic (M := unitReward M) hM) hγ0 hγ1 π

/-! ### Action values with a terminal state -/

-- The action values at a nonterminal state.
private lemma qValue_some (M : MDP S A ℝ) (γ : ℝ) (V : Option S → ℝ) (s : S) (a : A) :
    qValue (withEnd M) γ V (some s) a = M.reward s a +
      γ * ((1 - ∑ y, M.prob s a y) * V none + ∑ y, M.prob s a y * V (some y)) := by
  simp only [qValue, Fintype.sum_option]
  rfl

-- The action values at the terminal state.
private lemma qValue_none (M : MDP S A ℝ) (γ : ℝ) (V : Option S → ℝ) (a : A) :
    qValue (withEnd M) γ V none a = γ * V none := by
  simp [qValue, Fintype.sum_option, withEnd]

-- Every value vanishes at the terminal state.
private lemma policyValue_none {M : MDP S A ℝ} (hM : (withEnd M).Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : Option S → A) :
    policyValue (withEnd M) γ hM hγ0 hγ1 π none = 0 := by
  have h := congrFun (policyBellman_policyValue hM hγ0 hγ1 π) none
  simp only [policyBellman, qValue_none] at h
  have : (1 - γ) * policyValue (withEnd M) γ hM hγ0 hγ1 π none = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (by linarith)

-- If the Bellman image of `W` under a policy is below `W`, the value of the policy is below `W`:
-- the value minus `W` is the value of the residual (`policyValue_sub_eq_mrpValue_residual`), at
-- most `0` by `Simplex.mrpValue_le` with the function `0`.
private lemma policyValue_le_of_policyBellman_le {N : MDP S A ℝ} (hN : N.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) {W : S → ℝ} (h : policyBellman N γ π W ≤ W) :
    policyValue N γ hN hγ0 hγ1 π ≤ W := by
  classical
  have h0 := Simplex.mrpValue_le (transitionMatrix_mem_rowStochastic hN π) hγ0 hγ1
    (c := policyBellman N γ π W - W) (V := 0) fun s => by
      have := h s
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      change policyBellman N γ π W s - W s ≤ 0
      linarith
  intro s
  have h1 := congrFun (policyValue_sub_eq_mrpValue_residual hN hγ0 hγ1 π W) s
  have h2 := h0 s
  change policyValue N γ hN hγ0 hγ1 π s - W s = _ at h1
  change _ ≤ 0 at h2
  linarith

/-- **Adding $c$ to the reward of every step adds $c$ times the discounted length $L^\pi$ to the
value of every policy; $1 \le L^\pi \le 1/(1 - \gamma)$ at the states before the end, with equality
on the right when the episode never ends under the policy, so that when no episode ends a constant
changes no difference of values.** Let $S$ be a finite set of states, $A$ a set of actions,
$r(s, a)$ real rewards and $P(s, a, s') \ge 0$ transition weights with
$\sum_{s'} P(s, a, s') \le 1$, where the missing mass is the probability that the episode ends,
after which every reward is $0$; let $0 \le \gamma < 1$. For a real number $c$ and a deterministic
stationary policy $\pi$, let $V^\pi_c$ be the value of $\pi$ with discount $\gamma$ when the reward
of every step before the end is $r(s, a) + c$, and let $L^\pi$ be the discounted length of the
episode, the value of $\pi$ when the reward of every step before the end is $1$; the end is a state
where these values are $0$. Then:

1. $V^\pi_c = V^\pi_0 + c L^\pi$ at every state, the end included;
2. $L^\pi = 0$ at the end;
3. $1 \le L^\pi(s) \le 1/(1 - \gamma)$ for every $s \in S$;
4. if $\sum_{s'} P(s, \pi(s), s') = 1$ for every $s \in S$, then $L^\pi(s) = 1/(1 - \gamma)$ for
   every $s \in S$;
5. if $\sum_{s'} P(s, a, s') = 1$ for all $s \in S$ and actions $a$, then
   $V^\pi_c(s) - V^{\pi'}_c(s) = V^\pi_0(s) - V^{\pi'}_0(s)$ for every policy $\pi'$ and every
   $s \in S$.

Source: the upper bound of item 3 is a case of the bound of the values of rewards in $[0, 1]$ by
$1/(1 - \gamma)$: Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*,
online draft at rltheorybook.github.io, Section 1.1.1 and Lemma 2.3 (not read; unverified). Derived
here: the other items, with their proofs. -/
theorem value_with_bonus (M : MDP S A ℝ) (hM : M.Substochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (c : ℝ) (π : Option S → A) :
    policyValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 π =
      policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π +
        c • discountedLength M hM hγ0 hγ1 π ∧
    discountedLength M hM hγ0 hγ1 π none = 0 ∧
    (∀ s, 1 ≤ discountedLength M hM hγ0 hγ1 π (some s) ∧
      discountedLength M hM hγ0 hγ1 π (some s) ≤ 1 / (1 - γ)) ∧
    ((∀ s, ∑ y, M.prob s (π (some s)) y = 1) →
      ∀ s, discountedLength M hM hγ0 hγ1 π (some s) = 1 / (1 - γ)) ∧
    ((∀ s a, ∑ y, M.prob s a y = 1) → ∀ (π' : Option S → A) (s : S),
      policyValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 π (some s) -
          policyValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 π' (some s) =
        policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π (some s) -
          policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π' (some s)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hS := withEnd_stochastic hM
  have hL := withEnd_stochastic (M := unitReward M) hM
  -- the bonus value is the value plus `c` times the discounted length
  have hdec : ∀ π : Option S → A,
      policyValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 π =
        policyValue (withEnd M) γ hS hγ0 hγ1 π + c • discountedLength M hM hγ0 hγ1 π := by
    intro π
    refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 π ?_).symm
    have h0 := policyBellman_policyValue hS hγ0 hγ1 π
    have h1 := policyBellman_policyValue hL hγ0 hγ1 π
    funext s
    have e0 := congrFun h0 s
    have e1 := congrFun h1 s
    rcases s with _ | s
    · simp only [policyBellman, qValue_none, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 ⊢
      unfold discountedLength
      linear_combination e0 + c * e1
    · simp only [policyBellman, qValue_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 ⊢
      unfold discountedLength
      simp only [addBonus, unitReward] at e1 ⊢
      rw [← e0, ← e1]
      simp only [mul_add, sum_add_distrib, ← mul_assoc, mul_comm _ c]
      simp only [mul_assoc, ← mul_sum]
      ring
  have hnone : discountedLength M hM hγ0 hγ1 π none = 0 := policyValue_none hL hγ0 hγ1 π
  -- the indicator of the nonterminal states is below the discounted length
  have hlow : ∀ s, 1 ≤ discountedLength M hM hγ0 hγ1 π (some s) := by
    have h := le_policyValue_of_le_policyBellman hL hγ0 hγ1 π
      (V := fun o => o.elim 0 fun _ => 1) (fun o => by
        rcases o with _ | s
        · simp [policyBellman, qValue_none]
        · simp only [policyBellman, qValue_some, unitReward, Option.elim, mul_zero, zero_add,
            mul_one]
          have : 0 ≤ ∑ y, M.prob s (π (some s)) y := sum_nonneg fun y _ => hM.1 _ _ y
          nlinarith)
    exact fun s => h (some s)
  -- the constant `1 / (1 - γ)` on the nonterminal states is above it
  have hup : ∀ s, discountedLength M hM hγ0 hγ1 π (some s) ≤ 1 / (1 - γ) := by
    have h := policyValue_le_of_policyBellman_le hL hγ0 hγ1 π
      (W := fun o => o.elim 0 fun _ => 1 / (1 - γ)) (fun o => by
        rcases o with _ | s
        · simp [policyBellman, qValue_none]
        · simp only [policyBellman, qValue_some, unitReward, Option.elim, mul_zero, zero_add]
          have hs := hM.2 s (π (some s))
          rw [← sum_mul]
          rw [le_div_iff₀ h1γ]
          have : γ * ((∑ y, M.prob s (π (some s)) y) * (1 / (1 - γ))) * (1 - γ) =
              γ * ∑ y, M.prob s (π (some s)) y := by field_simp
          nlinarith)
    exact fun s => h (some s)
  -- without end the discounted length is `1 / (1 - γ)`
  have hfull : ∀ π : Option S → A, (∀ s, ∑ y, M.prob s (π (some s)) y = 1) →
      ∀ s, discountedLength M hM hγ0 hγ1 π (some s) = 1 / (1 - γ) := by
    intro π hπ s
    have h := eq_policyValue_of_policyBellman_eq hL hγ0 hγ1 π
      (V := fun o => o.elim 0 fun _ => 1 / (1 - γ)) (by
        funext o
        rcases o with _ | s
        · simp [policyBellman, qValue_none]
        · simp only [policyBellman, qValue_some, unitReward, Option.elim, mul_zero, zero_add]
          rw [← sum_mul, hπ s]
          field_simp
          ring)
    exact (congrFun h (some s)).symm
  refine ⟨hdec π, hnone, fun s => ⟨hlow s, hup s⟩, hfull π, fun hall π' s => ?_⟩
  rw [hdec π, hdec π']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfull π (fun s => hall s _) s, hfull π' (fun s => hall s _) s]
  ring

/-! ### The optimal value as a function of the bonus -/

/-- **With finitely many actions, the optimal value with the bonus $c$ at every step is the largest
of the affine functions $V^\pi_0 + c L^\pi$ over the policies, hence convex in $c$; and if $c < c'$,
a policy optimal for $c$ has, at every state, a discounted length at most that of a policy optimal
for $c'$.** Let $S$ be a finite set of states, $A$ a set of actions, $r(s, a)$ real rewards and
$P(s, a, s') \ge 0$ transition weights with $\sum_{s'} P(s, a, s') \le 1$, where the missing mass is
the probability that the episode ends, after which every reward is $0$; let $0 \le \gamma < 1$. For
a real number $c$ and a deterministic stationary policy $\pi$, let $V^\pi_c$ be the value of $\pi$
with discount $\gamma$ when the reward of every step before the end is $r(s, a) + c$, and let
$L^\pi$ be the discounted length of the episode, the value of $\pi$ when the reward of every step
before the end is $1$; the end is a state where these values are $0$. Assume that $A$ is finite and
nonempty, and let $V^*_c$ be the optimal value with the bonus $c$. A policy $\pi$ is optimal for $c$
when $V^\pi_c = V^*_c$ at every state. Then:

1. $V^*_c(s) = \max_\pi \bigl(V^\pi_0(s) + c L^\pi(s)\bigr)$ for every $c$ and every state $s$, the
   maximum being over the deterministic stationary policies;
2. $c \mapsto V^*_c(s)$ is convex for every state $s$;
3. if $c < c'$, $\pi$ is optimal for $c$ and $\pi'$ is optimal for $c'$, then $L^\pi \le L^{\pi'}$
   at every state.

Source: derived here. -/
theorem optimal_with_bonus [Fintype A] [Nonempty A] [DecidableEq S] (M : MDP S A ℝ)
    (hM : M.Substochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ (c : ℝ) (s : Option S),
      optimalValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 s =
        univ.sup' univ_nonempty fun π : Option S → A =>
          policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
            c * discountedLength M hM hγ0 hγ1 π s) ∧
    (∀ s : Option S, ConvexOn ℝ Set.univ fun c =>
      optimalValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 s) ∧
    ∀ (c c' : ℝ) (π π' : Option S → A), c < c' →
      policyValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 π =
        optimalValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 →
      policyValue (withEnd (addBonus M c')) γ (withEnd_stochastic hM) hγ0 hγ1 π' =
        optimalValue (withEnd (addBonus M c')) γ (withEnd_stochastic hM) hγ0 hγ1 →
      discountedLength M hM hγ0 hγ1 π ≤ discountedLength M hM hγ0 hγ1 π' := by
  have hdec := fun c π => (value_with_bonus M hM hγ0 hγ1 c π).1
  -- the optimal value is the largest value of a policy, attained by a greedy policy
  have hmax : ∀ (c : ℝ) (s : Option S),
      optimalValue (withEnd (addBonus M c)) γ (withEnd_stochastic hM) hγ0 hγ1 s =
        univ.sup' univ_nonempty fun π : Option S → A =>
          policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
            c * discountedLength M hM hγ0 hγ1 π s := by
    intro c s
    have hS := withEnd_stochastic (M := addBonus M c) hM
    apply le_antisymm
    · have hg := policyValue_greedy hS hγ0 hγ1
      calc optimalValue (withEnd (addBonus M c)) γ hS hγ0 hγ1 s
        _ = policyValue (withEnd (addBonus M c)) γ hS hγ0 hγ1
              (greedy (withEnd (addBonus M c)) γ
                (optimalValue (withEnd (addBonus M c)) γ hS hγ0 hγ1)) s := by rw [hg]
        _ = _ := by rw [hdec]; rfl
        _ ≤ _ := le_sup' (fun π : Option S → A =>
              policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
                c * discountedLength M hM hγ0 hγ1 π s) (mem_univ _)
    · refine sup'_le _ _ fun π _ => ?_
      have h := policyValue_le_optimalValue hS hγ0 hγ1 π s
      rw [hdec] at h
      exact h
  refine ⟨hmax, fun s => ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, ?_⟩
  · -- the largest of affine functions of the bonus is convex
    simp only [hmax, smul_eq_mul]
    refine sup'_le _ _ fun π _ => ?_
    have hx := le_sup' (fun π : Option S → A =>
      policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
        x * discountedLength M hM hγ0 hγ1 π s) (mem_univ π)
    have hy := le_sup' (fun π : Option S → A =>
      policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
        y * discountedLength M hM hγ0 hγ1 π s) (mem_univ π)
    have e : policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
        (a * x + b * y) * discountedLength M hM hγ0 hγ1 π s =
      a * (policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
        x * discountedLength M hM hγ0 hγ1 π s) +
      b * (policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s +
        y * discountedLength M hM hγ0 hγ1 π s) := by
      linear_combination (policyValue (withEnd M) γ (withEnd_stochastic hM) hγ0 hγ1 π s) * hab.symm
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  · -- add the two optimality inequalities
    intro c c' π π' hcc' hπ hπ' s
    have h1 := policyValue_le_optimalValue (withEnd_stochastic (M := addBonus M c) hM) hγ0 hγ1
      π' s
    have h2 := policyValue_le_optimalValue (withEnd_stochastic (M := addBonus M c') hM) hγ0 hγ1
      π s
    rw [← hπ, hdec, hdec] at h1
    rw [← hπ', hdec, hdec] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    have : (c' - c) * discountedLength M hM hγ0 hγ1 π s ≤
        (c' - c) * discountedLength M hM hγ0 hγ1 π' s := by linarith
    exact le_of_mul_le_mul_left this (by linarith)

/-! ### A corridor -/

/-- **A corridor where the agent can wait.** For a natural number $n$, the states are $0, \dots, n -
1$ and the actions $0$ and $1$. The action $0$ goes from $k$ to $k + 1$ for $k < n - 1$, and from
$n - 1$ to the end of the episode with the reward $1$; every other reward is $0$. The action $1$
waits: it stays at $k$.

Source: introduced here. -/
def waitCorridor (n : ℕ) : MDP (Fin n) (Fin 2) ℝ where
  reward k a := if a = 0 ∧ (k : ℕ) + 1 = n then 1 else 0
  prob k a k' := if a = 0 then (if (k' : ℕ) = k + 1 then 1 else 0) else (if k' = k then 1 else 0)

/-- **A corridor where the agent can give up.** For a natural number $n$, the states are $0, \dots,
n - 1$ and the actions $0$ and $1$. The action $0$ goes from $k$ to $k + 1$ for $k < n - 1$, and
from $n - 1$ to the end of the episode with the reward $1$; every other reward is $0$. The action
$1$ gives up: it ends the episode with the reward $0$.

Source: introduced here. -/
def quitCorridor (n : ℕ) : MDP (Fin n) (Fin 2) ℝ where
  reward k a := if a = 0 ∧ (k : ℕ) + 1 = n then 1 else 0
  prob k a k' := if a = 0 then (if (k' : ℕ) = k + 1 then 1 else 0) else 0

-- The sum over the next states of the forward step.
private lemma sum_next {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    ∑ k' : Fin n, (if (k' : ℕ) = k + 1 then (1 : ℝ) else 0) * f k' =
      if h : (k : ℕ) + 1 < n then f ⟨k + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [sum_eq_single ⟨k + 1, h⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ k + 1 := fun h' => hb (Fin.ext h')
      simp [this]
    · simp
  · refine sum_eq_zero fun b _ => ?_
    have : (b : ℕ) ≠ k + 1 := by omega
    simp [this]

-- The sum over the next states of the step that stays.
private lemma sum_stay {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    ∑ k' : Fin n, (if k' = k then (1 : ℝ) else 0) * f k' = f k := by
  simp

/-- **The corridor where the agent can wait has substochastic transitions.** For every $n$, its
transition weights are nonnegative and sum to at most $1$ over the next state.

Source: derived here. -/
theorem waitCorridor_substochastic (n : ℕ) : (waitCorridor n).Substochastic := by
  refine ⟨fun k a k' => ?_, fun k a => ?_⟩
  · simp only [waitCorridor]
    split_ifs <;> norm_num
  · have h1 := sum_next k fun _ => 1
    have h2 := sum_stay k fun _ => 1
    simp only [mul_one] at h1 h2
    simp only [waitCorridor]
    split_ifs
    · rw [h1]
      split_ifs <;> norm_num
    · rw [h2]

/-- **The corridor where the agent can give up has substochastic transitions.** For every $n$, its
transition weights are nonnegative and sum to at most $1$ over the next state.

Source: derived here. -/
theorem quitCorridor_substochastic (n : ℕ) : (quitCorridor n).Substochastic := by
  refine ⟨fun k a k' => ?_, fun k a => ?_⟩
  · simp only [quitCorridor]
    split_ifs <;> norm_num
  · have h1 := sum_next k fun _ => 1
    simp only [mul_one] at h1
    simp only [quitCorridor]
    split_ifs
    · rw [h1]
      split_ifs <;> norm_num
    · simp

-- The value of going forward in a corridor with the bonus `c`: it solves the equation of the
-- policy, written for both corridors at once.
private lemma go_value {n : ℕ} {γ c : ℝ} (k : Fin n) :
    (if (k : ℕ) + 1 = n then (1 : ℝ) else 0) + c + γ * (
      (1 - if (k : ℕ) + 1 < n then 1 else 0) * 0 +
        if (k : ℕ) + 1 < n then
          c * ∑ t ∈ range (n - (k + 1)), γ ^ t + γ ^ (n - 1 - (k + 1)) else 0) =
      c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k) := by
  have hk := k.isLt
  by_cases h : (k : ℕ) + 1 < n
  · have e1 : n - (k : ℕ) = (n - (k + 1)) + 1 := by omega
    have e2 : n - 1 - (k : ℕ) = (n - 1 - (k + 1)) + 1 := by omega
    have hne : (k : ℕ) + 1 ≠ n := by omega
    simp only [h, hne, ↓reduceIte, sub_self, zero_mul, zero_add]
    rw [e1, e2, sum_range_succ', pow_succ]
    simp only [pow_succ, ← sum_mul]
    ring
  · have heq : (k : ℕ) + 1 = n := by omega
    have e1 : n - (k : ℕ) = 1 := by omega
    have e2 : n - 1 - (k : ℕ) = 0 := by omega
    simp [heq, e1, e2]
    ring

-- `(1 - γ)` times the value of going forward, minus the bonus.
private lemma go_identity {n : ℕ} {γ c : ℝ} (k : Fin n) :
    (1 - γ) * (c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k)) - c =
      γ ^ (n - 1 - k) * ((1 - γ) - c * γ) := by
  have e : n - (k : ℕ) = (n - 1 - k) + 1 := by have := k.isLt; omega
  have h := mul_neg_geom_sum γ (n - 1 - k + 1)
  rw [e]
  rw [pow_succ] at h
  linear_combination c * h

-- The largest of two values on `Fin 2`.
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

-- A policy has the value `W` exactly when its action is greedy-consistent with `W` everywhere.
private lemma policyValue_eq_iff {T B : Type*} [Fintype T] {N : MDP T B ℝ} (hN : N.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : T → ℝ} (π : T → B) :
    policyValue N γ hN hγ0 hγ1 π = W ↔ ∀ s, qValue N γ W s (π s) = W s := by
  constructor
  · intro h s
    have := congrFun (policyBellman_policyValue hN hγ0 hγ1 π) s
    rw [h] at this
    exact this
  · intro h
    exact (eq_policyValue_of_policyBellman_eq hN hγ0 hγ1 π (funext h)).symm

-- The action values in the waiting corridor with the bonus `c`.
private lemma qValue_wait {n : ℕ} {γ c : ℝ} (V : Option (Fin n) → ℝ) (k : Fin n) :
    qValue (withEnd (addBonus (waitCorridor n) c)) γ V (some k) 0 =
      (if (k : ℕ) + 1 = n then 1 else 0) + c + γ * ((1 - if (k : ℕ) + 1 < n then 1 else 0) *
        V none + if h : (k : ℕ) + 1 < n then V (some ⟨k + 1, h⟩) else 0) ∧
    qValue (withEnd (addBonus (waitCorridor n) c)) γ V (some k) 1 =
      c + γ * V (some k) := by
  have h1 := sum_next k fun _ => 1
  have h2 := sum_next k fun y => V (some y)
  have h3 := sum_stay k fun _ => 1
  have h4 := sum_stay k fun y => V (some y)
  simp only [mul_one] at h1 h3
  refine ⟨?_, ?_⟩
  · rw [qValue_some]
    simp only [addBonus, waitCorridor, ↓reduceIte, true_and, h1, h2]
    split_ifs <;> simp
  · rw [qValue_some]
    simp only [addBonus, waitCorridor, one_ne_zero, ↓reduceIte, false_and, h3, h4]
    ring

-- The action values in the corridor with giving up and the bonus `c`.
private lemma qValue_quit {n : ℕ} {γ c : ℝ} (V : Option (Fin n) → ℝ) (k : Fin n) :
    qValue (withEnd (addBonus (quitCorridor n) c)) γ V (some k) 0 =
      (if (k : ℕ) + 1 = n then 1 else 0) + c + γ * ((1 - if (k : ℕ) + 1 < n then 1 else 0) *
        V none + if h : (k : ℕ) + 1 < n then V (some ⟨k + 1, h⟩) else 0) ∧
    qValue (withEnd (addBonus (quitCorridor n) c)) γ V (some k) 1 = c + γ * V none := by
  have h1 := sum_next k fun _ => 1
  have h2 := sum_next k fun y => V (some y)
  simp only [mul_one] at h1
  refine ⟨?_, ?_⟩
  · rw [qValue_some]
    simp only [addBonus, quitCorridor, ↓reduceIte, true_and, h1, h2]
    split_ifs <;> simp
  · rw [qValue_some]
    simp [addBonus, quitCorridor]

-- The value of going forward, as a function on the states with the terminal state.
private noncomputable def goValue (n : ℕ) (γ c : ℝ) : Option (Fin n) → ℝ :=
  fun o => o.elim 0 fun k => c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k)

-- The value of going forward in the waiting corridor.
private lemma policyValue_go_wait {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    policyValue (withEnd (addBonus (waitCorridor n) c)) γ
      (withEnd_stochastic (waitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 0) =
      goValue n γ c := by
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ ?_).symm
  funext o
  rcases o with _ | k
  · simp [policyBellman, qValue_none, goValue]
  · simp only [policyBellman, (qValue_wait _ k).1]
    simp only [goValue, Option.elim, dite_eq_ite]
    exact go_value k

-- The value of going forward in the corridor with giving up.
private lemma policyValue_go_quit {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    policyValue (withEnd (addBonus (quitCorridor n) c)) γ
      (withEnd_stochastic (quitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 0) =
      goValue n γ c := by
  refine (eq_policyValue_of_policyBellman_eq _ hγ0 hγ1 _ ?_).symm
  funext o
  rcases o with _ | k
  · simp [policyBellman, qValue_none, goValue]
  · simp only [policyBellman, (qValue_quit _ k).1]
    simp only [goValue, Option.elim, dite_eq_ite]
    exact go_value k

-- Every element of `Fin 2` is `0` or `1`.
private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- **In a corridor of $n$ steps to a goal that pays $1$, where the agent goes forward or waits,
with a bonus $c$ at every step and $0 < \gamma < 1$, the agent goes to the goal in every optimal
policy when $c < (1 - \gamma)/\gamma$, and waits for ever in every optimal policy when
$c > (1 - \gamma)/\gamma$, whatever $n$; at $c = (1 - \gamma)/\gamma$ going forward and waiting have
the same value.** Take the states $0, \dots, n - 1$ and two actions. The action $0$ goes from $k$ to
$k + 1$, and from $n - 1$ to the end of the episode with the reward $1$; the action $1$ waits,
staying at $k$ with the reward $0$. Let $0 < \gamma < 1$, let $c$ be a real number added to the
reward of every step before the end, and take values with discount $\gamma$, the end having the
value $0$. A policy is optimal when its value equals the optimal value at every state. Then:

1. the policy that always goes forward has the value
   $c \sum_{t < n - k} \gamma^t + \gamma^{n - 1 - k}$ at $k$;
2. the policy that always waits has the value $c/(1 - \gamma)$ at every state $k$;
3. if $c < (1 - \gamma)/\gamma$, a policy is optimal exactly when it goes forward at every state;
4. if $c > (1 - \gamma)/\gamma$, a policy is optimal exactly when it waits at the state $n - 1$, and
   every optimal policy has the discounted length $1/(1 - \gamma)$ at every state, so that its
   episodes never end;
5. if $c = (1 - \gamma)/\gamma$, the policies that always go forward and always wait have the same
   value at every state.

Source: derived here. -/
theorem corridor_bonus {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (c : ℝ) :
    (∀ k : Fin n, policyValue (withEnd (addBonus (waitCorridor n) c)) γ
        (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 (fun _ => 0) (some k) =
      c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k)) ∧
    (∀ k : Fin n, policyValue (withEnd (addBonus (waitCorridor n) c)) γ
        (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 (fun _ => 1) (some k) =
      c / (1 - γ)) ∧
    (c < (1 - γ) / γ → ∀ π : Option (Fin n) → Fin 2,
      (policyValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 π =
        optimalValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 ↔
      ∀ k, π (some k) = 0)) ∧
    ((1 - γ) / γ < c → ∀ π : Option (Fin n) → Fin 2,
      (policyValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 π =
        optimalValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 ↔
      ∀ k : Fin n, (k : ℕ) + 1 = n → π (some k) = 1) ∧
      (policyValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 π =
        optimalValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 →
      ∀ k, discountedLength (waitCorridor n) (waitCorridor_substochastic n) hγ0.le hγ1 π
        (some k) = 1 / (1 - γ))) ∧
    (c = (1 - γ) / γ →
      policyValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 (fun _ => 0) =
        policyValue (withEnd (addBonus (waitCorridor n) c)) γ
          (withEnd_stochastic (waitCorridor_substochastic n)) hγ0.le hγ1 (fun _ => 1)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hS := withEnd_stochastic (M := addBonus (waitCorridor n) c) (waitCorridor_substochastic n)
  have hgo := policyValue_go_wait (n := n) hγ0.le hγ1 c
  -- the value of waiting for ever
  set W : Option (Fin n) → ℝ := fun o => o.elim 0 fun _ => c / (1 - γ) with hW
  have hwait : policyValue (withEnd (addBonus (waitCorridor n) c)) γ hS hγ0.le hγ1
      (fun _ => 1) = W := by
    refine (eq_policyValue_of_policyBellman_eq hS hγ0.le hγ1 _ ?_).symm
    funext o
    rcases o with _ | k
    · simp [policyBellman, qValue_none, hW]
    · simp only [policyBellman]
      rw [(qValue_wait W k).2]
      simp only [hW, Option.elim]
      field_simp
      ring
  -- the threshold in the form `(1 - γ) - c γ`
  have hthr : ∀ {x : ℝ}, x < (1 - γ) / γ ↔ 0 < (1 - γ) - x * γ := by
    intro x
    rw [lt_div_iff₀ hγ0]
    constructor <;> intro h <;> linarith
  have hthr' : ∀ {x : ℝ}, (1 - γ) / γ < x ↔ (1 - γ) - x * γ < 0 := by
    intro x
    rw [div_lt_iff₀ hγ0]
    constructor <;> intro h <;> linarith
  refine ⟨fun k => by rw [hgo]; rfl, fun k => by simp only [hwait, hW, Option.elim], fun hc π => ?_,
    fun hc π => ?_, fun hc => ?_⟩
  · -- a small bonus: going forward is the only optimal action
    have hpos : 0 < (1 - γ) - c * γ := hthr.1 hc
    have hgap : ∀ k : Fin n, c + γ * goValue n γ c (some k) < goValue n γ c (some k) := by
      intro k
      have := go_identity (γ := γ) (c := c) k
      have hp : 0 < γ ^ (n - 1 - (k : ℕ)) * ((1 - γ) - c * γ) := mul_pos (pow_pos hγ0 _) hpos
      simp only [goValue, Option.elim]
      linarith
    have hq0 : ∀ k : Fin n, qValue (withEnd (addBonus (waitCorridor n) c)) γ (goValue n γ c)
        (some k) 0 = goValue n γ c (some k) := by
      intro k
      have := congrFun (policyBellman_policyValue hS hγ0.le hγ1 (fun _ => 0)) (some k)
      rw [hgo] at this
      exact this
    have hopt : optimalValue (withEnd (addBonus (waitCorridor n) c)) γ hS hγ0.le hγ1 =
        goValue n γ c := by
      refine (eq_optimalValue_of_bellman_eq hS hγ0.le hγ1 ?_).symm
      funext o
      rcases o with _ | k
      · simp [bellman, qValue_none, goValue]
      · simp only [bellman, sup'_fin_two, hq0, (qValue_wait _ k).2]
        exact max_eq_left (hgap k).le
    rw [hopt, policyValue_eq_iff]
    constructor
    · intro h k
      rcases fin_two_cases (π (some k)) with h0 | h0
      · exact h0
      · have := h (some k)
        rw [h0, (qValue_wait _ k).2] at this
        exact absurd this (hgap k).ne
    · intro h o
      rcases o with _ | k
      · simp [qValue_none, goValue]
      · rw [h k, hq0]
  · -- a large bonus: waiting at the last state is optimal
    have hneg : (1 - γ) - c * γ < 0 := hthr'.1 hc
    have hlast : 1 + c < c / (1 - γ) := by
      rw [lt_div_iff₀ h1γ]
      nlinarith
    have hq : ∀ (k : Fin n) (a : Fin 2),
        qValue (withEnd (addBonus (waitCorridor n) c)) γ W (some k) a =
        if a = 0 ∧ (k : ℕ) + 1 = n then 1 + c else c / (1 - γ) := by
      intro k a
      rcases fin_two_cases a with ha | ha
      · rw [ha, (qValue_wait W k).1]
        simp only [hW, Option.elim, true_and]
        by_cases h : (k : ℕ) + 1 < n
        · have hne : (k : ℕ) + 1 ≠ n := by omega
          simp only [h, hne, ↓reduceIte, ↓reduceDIte]
          field_simp
          ring
        · have heq : (k : ℕ) + 1 = n := by have := k.isLt; omega
          simp only [h, ↓reduceDIte]
          simp only [heq, ↓reduceIte]
          ring
      · rw [ha, (qValue_wait W k).2]
        simp only [hW, Option.elim, one_ne_zero, false_and, ↓reduceIte]
        field_simp
        ring
    have hopt : optimalValue (withEnd (addBonus (waitCorridor n) c)) γ hS hγ0.le hγ1 = W := by
      refine (eq_optimalValue_of_bellman_eq hS hγ0.le hγ1 ?_).symm
      funext o
      rcases o with _ | k
      · simp [bellman, qValue_none, hW]
      · simp only [bellman, sup'_fin_two, hq]
        simp only [true_and, one_ne_zero, false_and, ↓reduceIte, hW, Option.elim]
        split_ifs
        · exact max_eq_right hlast.le
        · exact max_self _
    have hiff : policyValue (withEnd (addBonus (waitCorridor n) c)) γ hS hγ0.le hγ1 π =
        optimalValue (withEnd (addBonus (waitCorridor n) c)) γ hS hγ0.le hγ1 ↔
        ∀ k : Fin n, (k : ℕ) + 1 = n → π (some k) = 1 := by
      rw [hopt, policyValue_eq_iff]
      constructor
      · intro h k hk
        rcases fin_two_cases (π (some k)) with h0 | h0
        · have := h (some k)
          rw [h0, hq] at this
          simp only [true_and, hk, ↓reduceIte, hW, Option.elim] at this
          exact absurd this hlast.ne
        · exact h0
      · intro h o
        rcases o with _ | k
        · simp [qValue_none, hW]
        · rw [hq]
          simp only [hW, Option.elim]
          split_ifs with hk
          · exact absurd (h k hk.2) (by rw [hk.1]; decide)
          · rfl
    refine ⟨hiff, fun hπ k => ?_⟩
    -- an optimal policy never ends the episode
    have hrow : ∀ j : Fin n, ∑ y, (waitCorridor n).prob j (π (some j)) y = 1 := by
      intro j
      have h1 := sum_next j fun _ => 1
      have h3 := sum_stay j fun _ => 1
      simp only [mul_one] at h1 h3
      rcases fin_two_cases (π (some j)) with h0 | h0
      · have hj : (j : ℕ) + 1 < n := by
          by_contra hj
          have := hiff.1 hπ j (by have := j.isLt; omega)
          rw [h0] at this
          exact absurd this (by decide)
        simp only [h0, waitCorridor, ↓reduceIte, h1, hj, ↓reduceDIte]
      · simp only [h0, waitCorridor, one_ne_zero, ↓reduceIte, h3]
    exact (value_with_bonus (waitCorridor n) (waitCorridor_substochastic n) hγ0.le hγ1 c
      π).2.2.2.1 hrow k
  · -- at the threshold the two values agree
    rw [hgo, hwait]
    funext o
    rcases o with _ | k
    · rfl
    · have := go_identity (γ := γ) (c := c) k
      have h0 : (1 - γ) - c * γ = 0 := by rw [hc]; field_simp; ring
      rw [h0, mul_zero] at this
      simp only [goValue, hW, Option.elim]
      field_simp
      linarith

/-! ### Giving up -/

/-- **In a corridor of $n$ steps to a goal that pays $1$, where the agent goes forward or gives up,
which ends the episode, with a penalty $c$ at every step and $0 \le \gamma < 1$, giving up at once
at distance $m$ is strictly better than walking to the goal exactly when
$c(\gamma + \dots + \gamma^{m-1}) > \gamma^{m-1}$.** Take the states $0, \dots, n - 1$ and two
actions. The action $0$ goes from $k$ to $k + 1$, and from $n - 1$ to the end of the episode with
the reward $1$; the action $1$ ends the episode with the reward $0$. Let $0 \le \gamma < 1$, let $c$
be a real number subtracted from the reward of every step before the end, giving up included, and
take values with discount $\gamma$, the end having the value $0$. Then:

1. the policy that always goes forward has the value
   $-c \sum_{t < n - k} \gamma^t + \gamma^{n - 1 - k}$ at $k$;
2. the policy that always gives up has the value $-c$ at every state;
3. at every state $k$, at the distance $m = n - k$ from the goal, the value of always going forward
   is smaller than the value of giving up exactly when
   $\gamma^{m-1} < c \sum_{1 \le t < m} \gamma^t$.

Source: derived here. -/
theorem corridor_give_up {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    (∀ k : Fin n, policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ
        (withEnd_stochastic (quitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 0) (some k) =
      -c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k)) ∧
    (∀ k : Fin n, policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ
        (withEnd_stochastic (quitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 1) (some k) =
      -c) ∧
    ∀ k : Fin n,
      (policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ
          (withEnd_stochastic (quitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 0) (some k) <
        policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ
          (withEnd_stochastic (quitCorridor_substochastic n)) hγ0 hγ1 (fun _ => 1) (some k) ↔
      γ ^ (n - 1 - k) < c * ∑ t ∈ Ico 1 (n - k), γ ^ t) := by
  have hS := withEnd_stochastic (M := addBonus (quitCorridor n) (-c))
    (quitCorridor_substochastic n)
  have hgo := policyValue_go_quit (n := n) hγ0 hγ1 (-c)
  -- the value of giving up at once
  have hquit : policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ hS hγ0 hγ1
      (fun _ => 1) = fun o => o.elim 0 fun _ => -c := by
    refine (eq_policyValue_of_policyBellman_eq hS hγ0 hγ1 _ ?_).symm
    funext o
    rcases o with _ | k
    · simp [policyBellman, qValue_none]
    · simp only [policyBellman]
      rw [(qValue_quit _ k).2]
      simp
  have hval : ∀ k : Fin n, policyValue (withEnd (addBonus (quitCorridor n) (-c))) γ hS hγ0 hγ1
      (fun _ => 0) (some k) = -c * ∑ t ∈ range (n - k), γ ^ t + γ ^ (n - 1 - k) := fun k => by
    rw [hgo]
    rfl
  refine ⟨hval, fun k => by simp only [hquit, Option.elim], fun k => ?_⟩
  rw [hval, hquit]
  simp only [Option.elim]
  have hk : 0 < n - (k : ℕ) := by have := k.isLt; omega
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hk, pow_zero]
  constructor <;> intro h <;> linarith

end Cslib.Algorithms.Lean.MarkovDecision.BonusPerStep
