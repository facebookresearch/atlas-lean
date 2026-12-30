/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Changing one's mind only every k steps

Many agents choose an action only every $k$ steps and repeat it in between. What do they lose? Is
a smaller $k$ always better?

In a finite Markov decision process with rewards $r(s, a)$, transition probabilities $P$ and a
discount $0 \le \gamma < 1$, let $T_a V(s) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$. An agent
that holds each action for $k \ge 1$ steps has the best value $V_k$, the unique solution of
$V_k = \max_a T_a^k V_k$; it is the optimal value of the process that decides every $k$ steps, with
the discount $\gamma^k$.

* `deciding_more_often`: $V_k$ solves its equation and is its only solution, $V_1 = V^*$ is the
  usual optimal value, $V_{mk} \le V_k$ for every $m \ge 1$, and $V_k \le V^*$.
* `more_often_can_be_worse`: for $0 < \gamma < 1$ on the six-state circle,
  $V_2(0)<V_3(0)=V^*(0)=1/(1-\gamma)$ but $V_3(1)<V_2(1)$.
* `held_value_loss`: if from every state some action held for $k$ steps loses at most $\varepsilon$
  on the optimal value, then $V^* - V_k \le \varepsilon / (1 - \gamma^k)$; with $\varepsilon = 0$,
  $V_k = V^*$.

**Reading.** An agent that decides every $k$ steps never does worse than one that decides every $mk$
steps, because it keeps the decision times of the other. Without this inclusion a smaller number of
steps between two decisions can do worse from some states and better from others: on the circle,
from the state $0$, $2$ steps miss a change of the paying action that $3$ steps meet; from the state
$1$ it is the other way round. The loss of holding is at most, per decision, that of the best held
action, counted over the discounted number of decisions $1/(1 - \gamma^k)$. Nothing is claimed on
learning speed, exploration, or actions that end early.

## References

* R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework for temporal
  abstraction in reinforcement learning*, Artificial Intelligence 112, 1999, pp. 186–191 (not read;
  unverified)
* A. M. Metelli et al., *Control Frequency Adaptation via Action Persistence in Batch Reinforcement
  Learning*, ICML 2020, PMLR 119, 6862–6873, Definition 3.2 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.HeldActions

open Finset Filter Topology

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- **Transitions of an action held for several steps.** Let $M$ be a Markov decision process with
finitely many states and transition values $P(s, a, s')$, let $a$ be an action and $n$ a natural
number. The $n$-step value $P_a^n(s, s')$ of going from $s$ to $s'$ when $a$ is held is given by
$P_a^0(s, s') = 1$ if $s = s'$ and $0$ otherwise, and $P_a^{n+1}(s, s') = \sum_u P(s, a, u)\,
P_a^n(u, s')$.

Source: the transitions of the $k$-persistent process of A. M. Metelli et al., *Control Frequency
Adaptation via Action Persistence in Batch Reinforcement Learning*, ICML 2020, PMLR 119, 6862–6873,
Definition 3.2 (not read; unverified), written as matrix powers including power zero. -/
def heldProb (M : MDP S A ℝ) (a : A) : ℕ → S → S → ℝ
  | 0, s, s' => if s = s' then 1 else 0
  | n + 1, s, s' => ∑ u, M.prob s a u * heldProb M a n u s'

/-- **Process that decides every $k$ steps.** Let $M$ be a Markov decision process with finitely
many states, real rewards $r(s, a)$ and real transition values $P(s, a, s')$, let $\gamma$ be a real
number and $k$ a natural number. For an action $a$ let $T_a V(s) = r(s, a) + \gamma \sum_{s'} P(s,
a, s') V(s')$. The process that decides every $k$ steps has the same states and actions; the reward
of $a$ at $s$ is $(T_a^k 0)(s)$, the discounted reward of $k$ steps of $a$, and its transition value
from $s$ to $s'$ is the $k$-step value $P_a^k(s, s')$ of $a$, which is the probability of going from
$s$ to $s'$ in $k$ steps of $a$ when the values $P(s, a, s')$ are probabilities.

Source: this is the $k$-persistent Markov decision process of A. M. Metelli et al., *Control
Frequency Adaptation via Action Persistence in Batch Reinforcement Learning*, ICML 2020, PMLR 119,
6862–6873, Definition 3.2 (not read; unverified), with the rewards and the transitions of $k$ steps
and the discount $\gamma^k$. It is also the multi-step model, equations (6) and (7), p. 189, of the
options that hold one action for $k$ steps in R. S. Sutton, D. Precup and S. Singh, *Between MDPs
and semi-MDPs: A framework for temporal abstraction in reinforcement learning*, Artificial
Intelligence 112, 1999 (not read; unverified), where the discount is part of the transitions. -/
noncomputable def heldMDP (M : MDP S A ℝ) (γ : ℝ) (k : ℕ) : MDP S A ℝ where
  reward s a := (policyBellman M γ (fun _ => a))^[k] 0 s
  prob s a s' := heldProb M a k s s'

variable {M : MDP S A ℝ} {γ : ℝ}

-- Holding an action for `n` steps is affine in the final values.
private lemma iterate_hold (a : A) (V : S → ℝ) (n : ℕ) (s : S) :
    (policyBellman M γ (fun _ => a))^[n] V s =
      (policyBellman M γ (fun _ => a))^[n] 0 s + γ ^ n * ∑ s', heldProb M a n s s' * V s' := by
  induction n generalizing s with
  | zero => simp [heldProb]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [policyBellman, qValue, ih]
    have e1 : ∑ u, M.prob s a u * ((policyBellman M γ (fun _ => a))^[n] 0 u +
        γ ^ n * ∑ s', heldProb M a n u s' * V s') =
        ∑ u, M.prob s a u * (policyBellman M γ (fun _ => a))^[n] 0 u +
          γ ^ n * ∑ u, M.prob s a u * ∑ s', heldProb M a n u s' * V s' := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    have e2 : ∑ s', heldProb M a (n + 1) s s' * V s' =
        ∑ u, M.prob s a u * ∑ s', heldProb M a n u s' * V s' := by
      simp only [heldProb, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring

/-- **For stochastic one-step transitions on a finite state space, every nonnegative integer power
of a fixed action’s transition matrix is stochastic.** If the transition values $P(s, a, s')$ of a
Markov decision process with finitely many states are nonnegative and sum to $1$ over $s'$, then for
every natural number $k$ the $k$-step values $P_a^k(s, s')$ of the process that decides every $k$
steps are nonnegative and sum to $1$ over $s'$.

Source: derived here. -/
theorem heldMDP_stochastic (hM : M.Stochastic) (k : ℕ) : (heldMDP M γ k).Stochastic := by
  have h : ∀ n (a : A) s, (∀ s', 0 ≤ heldProb M a n s s') ∧ ∑ s', heldProb M a n s s' = 1 := by
    intro n a
    induction n with
    | zero =>
      intro s
      refine ⟨fun s' => ?_, ?_⟩
      · simp only [heldProb]
        split_ifs <;> norm_num
      · simp [heldProb]
    | succ n ih =>
      intro s
      refine ⟨fun s' => sum_nonneg fun u _ => mul_nonneg (hM.1 s a u) ((ih u).1 s'), ?_⟩
      simp only [heldProb]
      rw [sum_comm]
      simp only [← mul_sum, (ih _).2, mul_one]
      exact hM.2 s a
  exact ⟨fun s a s' => (h k a s).1 s', fun s a => (h k a s).2⟩

-- An action value of the process that decides every `k` steps is the action held `k` steps.
private lemma qValue_heldMDP {k : ℕ} (V : S → ℝ) (s : S) (a : A) :
    qValue (heldMDP M γ k) (γ ^ k) V s a = (policyBellman M γ (fun _ => a))^[k] V s := by
  rw [iterate_hold a V k s]
  rfl

variable [Fintype A] [Nonempty A]

-- The Bellman operator of the process that decides every `k` steps.
private lemma bellman_heldMDP {k : ℕ} (V : S → ℝ) (s : S) :
    bellman (heldMDP M γ k) (γ ^ k) V s =
      univ.sup' univ_nonempty fun a => (policyBellman M γ (fun _ => a))^[k] V s := by
  simp only [bellman, qValue_heldMDP]

/-- **Best value with actions held for $k$ steps.** Let $M$ be a Markov decision process with
finitely many states, finitely many actions (at least one), real rewards and transition
probabilities that are nonnegative and sum to $1$, let $0 \le \gamma < 1$ and $k \ge 1$. The best
value with actions held for $k$ steps is the optimal value $V_k$ of the process that decides every
$k$ steps, with the discount $\gamma^k$: the unique function with

$$V_k(s) = \max_a (T_a^k V_k)(s)$$

for every state $s$, where $T_a V(s) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$.

Source: this is the optimal value of the $k$-persistent process of A. M. Metelli et al., *Control
Frequency Adaptation via Action Persistence in Batch Reinforcement Learning*, ICML 2020, PMLR 119,
6862–6873, Definition 3.2 (not read; unverified); it is also the optimal value over the set of the
options that hold one action for $k$ steps, equation (10), p. 190, of R. S. Sutton, D. Precup and S.
Singh, *Between MDPs and semi-MDPs: A framework for temporal abstraction in reinforcement learning*,
Artificial Intelligence 112, 1999 (not read; unverified). -/
noncomputable def heldValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (k : ℕ) (hk : k ≠ 0) : S → ℝ :=
  optimalValue (heldMDP M γ k) (γ ^ k) (heldMDP_stochastic hM k) (pow_nonneg hγ0 k)
    (pow_lt_one₀ hγ0 hγ1 hk)

-- The best held value depends only on the number of steps.
private lemma heldValue_congr (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k k' : ℕ}
    (h : k = k') (hk : k ≠ 0) (hk' : k' ≠ 0) :
    heldValue M γ hM hγ0 hγ1 k hk = heldValue M γ hM hγ0 hγ1 k' hk' := by
  subst h
  rfl

-- A function below `m` steps of the Bellman operator of the process that decides every `k`
-- steps is below the best held value.
private lemma le_heldValue_of_le_iterate (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {k : ℕ} (hk : k ≠ 0) {m : ℕ} (hm : m ≠ 0) {W : S → ℝ}
    (h : W ≤ (bellman (heldMDP M γ k) (γ ^ k))^[m] W) : W ≤ heldValue M γ hM hγ0 hγ1 k hk := by
  set B := bellman (heldMDP M γ k) (γ ^ k) with hB
  have hmono : Monotone B := fun V W h =>
    bellman_mono (heldMDP_stochastic hM k) (pow_nonneg hγ0 k) h
  have hstep : ∀ n, W ≤ B^[m * n] W := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      exact ih.trans ((hmono.iterate (m * n)) h)
  have hlim := tendsto_valueIteration (heldMDP_stochastic (γ := γ) hM k) (pow_nonneg hγ0 k)
    (pow_lt_one₀ hγ0 hγ1 hk) W
  have hsub : Tendsto (fun n => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm)) tendsto_id
  have h2 := hlim.comp hsub
  intro s
  refine ge_of_tendsto' ((continuous_apply s).continuousAt.tendsto.comp h2) fun n => ?_
  exact hstep n s

/-- **In a finite Markov decision process with transition probabilities, nonempty actions and $0 \le
\gamma < 1$, the optimal value $V_k$ for holds of $k \ge 1$ steps uniquely solves the held-action
Bellman equation. For $m \ge 1$, $V_{mk} \le V_k \le V_1 = V^*$, the unrestricted optimum.** Let $M$
be a Markov decision process with finitely many states, finitely many actions (at least one), real
rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, and let $0 \le \gamma < 1$. For an action $a$ let $T_a V(s) = r(s, a) + \gamma \sum_{s'}
P(s, a, s') V(s')$, let $V^*$ be the optimal value and, for $k \ge 1$, let $V_k$ be the best value
of an agent that holds each action for $k$ steps, the unique solution of $V_k(s) = \max_a (T_a^k
V_k)(s)$. Then:

1. $V_k(s) = \max_a (T_a^k V_k)(s)$ for every state $s$;
2. every function $V$ with $V(s) = \max_a (T_a^k V)(s)$ for every state $s$ equals $V_k$;
3. $V_1 = V^*$;
4. $V_{mk} \le V_k$ for every $m \ge 1$;
5. $V_k \le V^*$.

Source: items 1 and 2 specialize the optimality equation of a set of options, equation (10), p. 190,
and its uniqueness, p. 191, and items 3 and 5 are the case of the primitive actions and the
comparison with unrestricted control: R. S. Sutton, D. Precup and S. Singh, *Between MDPs and
semi-MDPs: A framework for temporal abstraction in reinforcement learning*, Artificial Intelligence
112, 1999 (not read; unverified). Derived here: item 4, with its proof. -/
theorem deciding_more_often (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ}
    (hk : k ≠ 0) :
    (∀ s, heldValue M γ hM hγ0 hγ1 k hk s = univ.sup' univ_nonempty fun a =>
      (policyBellman M γ (fun _ => a))^[k] (heldValue M γ hM hγ0 hγ1 k hk) s) ∧
    (∀ V : S → ℝ, (∀ s, V s = univ.sup' univ_nonempty fun a =>
        (policyBellman M γ (fun _ => a))^[k] V s) → V = heldValue M γ hM hγ0 hγ1 k hk) ∧
    heldValue M γ hM hγ0 hγ1 1 one_ne_zero = optimalValue M γ hM hγ0 hγ1 ∧
    (∀ m (hm : m ≠ 0),
      heldValue M γ hM hγ0 hγ1 (m * k) (mul_ne_zero hm hk) ≤ heldValue M γ hM hγ0 hγ1 k hk) ∧
    heldValue M γ hM hγ0 hγ1 k hk ≤ optimalValue M γ hM hγ0 hγ1 := by
  -- the fixed-point equation and its uniqueness, for every number of steps
  have hfix : ∀ {j : ℕ} (hj : j ≠ 0) (s : S), heldValue M γ hM hγ0 hγ1 j hj s =
      univ.sup' univ_nonempty fun a =>
        (policyBellman M γ (fun _ => a))^[j] (heldValue M γ hM hγ0 hγ1 j hj) s := by
    intro j hj s
    rw [← bellman_heldMDP]
    exact (congrFun (bellman_optimalValue (heldMDP_stochastic hM j) (pow_nonneg hγ0 j)
      (pow_lt_one₀ hγ0 hγ1 hj)) s).symm
  have huniq : ∀ {j : ℕ} (hj : j ≠ 0) (V : S → ℝ), (∀ s, V s = univ.sup' univ_nonempty
      fun a => (policyBellman M γ (fun _ => a))^[j] V s) → V = heldValue M γ hM hγ0 hγ1 j hj := by
    intro j hj V hV
    refine eq_optimalValue_of_bellman_eq (heldMDP_stochastic hM j) (pow_nonneg hγ0 j)
      (pow_lt_one₀ hγ0 hγ1 hj) (funext fun s => ?_)
    rw [bellman_heldMDP, ← hV]
  -- one step: the optimal value
  have hone : heldValue M γ hM hγ0 hγ1 1 one_ne_zero = optimalValue M γ hM hγ0 hγ1 := by
    refine (huniq one_ne_zero _ fun s => ?_).symm
    have := congrFun (bellman_optimalValue hM hγ0 hγ1) s
    simp only [Function.iterate_one]
    exact this.symm
  -- deciding every `k` steps is at least as good as deciding every `m k` steps
  have hmul : ∀ {k : ℕ} (hk : k ≠ 0) m (hm : m ≠ 0),
      heldValue M γ hM hγ0 hγ1 (m * k) (mul_ne_zero hm hk) ≤ heldValue M γ hM hγ0 hγ1 k hk := by
    intro k hk m hm
    set W := heldValue M γ hM hγ0 hγ1 (m * k) (mul_ne_zero hm hk)
    set B := bellman (heldMDP M γ k) (γ ^ k) with hB
    have hTmono : ∀ a : A, Monotone (policyBellman M γ (fun _ => a))^[k] := fun a =>
      Monotone.iterate (fun V W h => policyBellman_mono hM hγ0 (fun _ => a) h) k
    have hBmono : Monotone B := fun V W h =>
      bellman_mono (heldMDP_stochastic hM k) (pow_nonneg hγ0 k) h
    have hle : ∀ (a : A) (V : S → ℝ), (policyBellman M γ (fun _ => a))^[k] V ≤ B V :=
      fun a V s => by
        rw [hB, bellman_heldMDP]
        exact le_sup' (fun a => (policyBellman M γ (fun _ => a))^[k] V s) (mem_univ a)
    have hiter : ∀ (a : A) (j : ℕ) (V : S → ℝ),
        ((policyBellman M γ (fun _ => a))^[k])^[j] V ≤ B^[j] V := by
      intro a j
      induction j with
      | zero => intro V; exact le_rfl
      | succ j ih =>
        intro V
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((hTmono a) (ih V)).trans (hle a _)
    refine le_heldValue_of_le_iterate hM hγ0 hγ1 hk hm fun s => ?_
    refine (hfix (mul_ne_zero hm hk) s).le.trans (sup'_le _ _ fun a _ => ?_)
    change (policyBellman M γ (fun _ => a))^[m * k] W s ≤ _
    rw [show m * k = k * m from mul_comm m k, Function.iterate_mul]
    exact hiter a m W s
  refine ⟨hfix hk, huniq hk, hone, hmul hk, ?_⟩
  calc heldValue M γ hM hγ0 hγ1 k hk
    _ = heldValue M γ hM hγ0 hγ1 (k * 1) (mul_ne_zero hk one_ne_zero) :=
        heldValue_congr hM hγ0 hγ1 (mul_one k).symm hk _
    _ ≤ heldValue M γ hM hγ0 hγ1 1 one_ne_zero := hmul one_ne_zero k hk
    _ = optimalValue M γ hM hγ0 hγ1 := hone

/-! ### What is lost -/

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- Shifting the final values by a constant shifts an action value by the discounted constant.
private lemma qValue_sub_const {N : MDP S A ℝ} (hN : N.Stochastic) (g : ℝ) (V : S → ℝ) (c : ℝ)
    (s : S) (a : A) : qValue N g (fun s' => V s' - c) s a = qValue N g V s a - g * c := by
  simp only [qValue, mul_sub, sum_sub_distrib, ← sum_mul, hN.2 s a]
  ring

/-- **In a finite Markov decision process with transition probabilities, nonempty actions, $0 \le
\gamma < 1$ and $k \ge 1$, if each state admits an action whose $k$-step hold loses at most
$\varepsilon$ on the optimal value, the optimal loss from holding is between $0$ and
$\varepsilon/(1-\gamma^k)$. It vanishes if each state admits a lossless hold.** Let $M$ be a Markov
decision process with finitely many states, finitely many actions (at least one), real rewards $r(s,
a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and
let $0 \le \gamma < 1$. For an action $a$ let $T_a V(s) = r(s, a) + \gamma \sum_{s'} P(s, a, s')
V(s')$, let $V^*$ be the optimal value and, for $k \ge 1$, let $V_k$ be the best value of an agent
that holds each action for $k$ steps, the unique solution of $V_k(s) = \max_a (T_a^k V_k)(s)$. Then:

1. for every real $\varepsilon$, if for every state $s$ some action $a$ has
   $V^*(s) - (T_a^k V^*)(s) \le \varepsilon$, then
   $0 \le V^*(s) - V_k(s) \le \varepsilon/(1 - \gamma^k)$ for every state $s$;
2. if for every state $s$ some action $a$ has $(T_a^k V^*)(s) = V^*(s)$, then $V_k = V^*$.

Source: the held-action model is the $k$-persistent process of A. M. Metelli et al., *Control
Frequency Adaptation via Action Persistence in Batch Reinforcement Learning*, ICML 2020, PMLR 119,
6862–6873, Definition 3.2 (not read; unverified). Derived here: items 1 and 2, with their proofs. -/
theorem held_value_loss (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : k ≠ 0) :
    (∀ ε : ℝ, (∀ s, ∃ a, optimalValue M γ hM hγ0 hγ1 s -
        (policyBellman M γ (fun _ => a))^[k] (optimalValue M γ hM hγ0 hγ1) s ≤ ε) →
      ∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - heldValue M γ hM hγ0 hγ1 k hk s ∧
        optimalValue M γ hM hγ0 hγ1 s - heldValue M γ hM hγ0 hγ1 k hk s ≤ ε / (1 - γ ^ k)) ∧
    ((∀ s, ∃ a, (policyBellman M γ (fun _ => a))^[k] (optimalValue M γ hM hγ0 hγ1) s =
        optimalValue M γ hM hγ0 hγ1 s) →
      heldValue M γ hM hγ0 hγ1 k hk = optimalValue M γ hM hγ0 hγ1) := by
  have hγk : γ ^ k < 1 := pow_lt_one₀ hγ0 hγ1 hk
  have hupper := (deciding_more_often hM hγ0 hγ1 hk).2.2.2.2
  have hbound : ∀ ε : ℝ, (∀ s, ∃ a, optimalValue M γ hM hγ0 hγ1 s -
      (policyBellman M γ (fun _ => a))^[k] (optimalValue M γ hM hγ0 hγ1) s ≤ ε) →
      ∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - heldValue M γ hM hγ0 hγ1 k hk s ∧
        optimalValue M γ hM hγ0 hγ1 s - heldValue M γ hM hγ0 hγ1 k hk s ≤ ε / (1 - γ ^ k) := by
    intro ε hε
    set c := ε / (1 - γ ^ k) with hc
    have hcε : c - γ ^ k * c = ε := by
      rw [hc]
      field_simp
    -- the optimal value lowered by `c` lies below its image
    have hU : (fun s => optimalValue M γ hM hγ0 hγ1 s - c) ≤
        (bellman (heldMDP M γ k) (γ ^ k))^[1] (fun s => optimalValue M γ hM hγ0 hγ1 s - c) := by
      intro s
      obtain ⟨a, ha⟩ := hε s
      rw [Function.iterate_one]
      refine le_trans ?_ (le_sup' (qValue (heldMDP M γ k) (γ ^ k)
        (fun s => optimalValue M γ hM hγ0 hγ1 s - c) s) (mem_univ a))
      rw [qValue_sub_const (heldMDP_stochastic hM k), qValue_heldMDP]
      linarith
    have hlow := le_heldValue_of_le_iterate hM hγ0 hγ1 hk one_ne_zero hU
    intro s
    exact ⟨sub_nonneg.2 (hupper s), by linarith [hlow s]⟩
  refine ⟨hbound, fun h0 => funext fun s => ?_⟩
  have := hbound 0 (fun s => by obtain ⟨a, ha⟩ := h0 s; exact ⟨a, by rw [ha, sub_self]⟩) s
  rw [zero_div] at this
  linarith [this.1, this.2]

/-! ### Deciding more often can be worse -/

/-- **Circle of six states.** The Markov decision process with the states $0, \dots, 5$ and the
actions $0$ and $1$, in which every action moves from the state $s$ to $s + 1$ modulo $6$ with
probability $1$, and the reward is $1$ for the action $0$ at the states $0, 1, 2$ and for the action
$1$ at the states $3, 4, 5$, and $0$ otherwise.

Source: introduced here. -/
noncomputable def circle : MDP (Fin 6) (Fin 2) ℝ where
  reward s a := if (s.val < 3 ∧ a = 0) ∨ (3 ≤ s.val ∧ a = 1) then 1 else 0
  prob s _ s' := if s' = s + 1 then 1 else 0

/-- **The transitions of the circle of six states are probabilities.** In the circle of six states,
the transition values from every state and action are nonnegative and sum to $1$.

Source: derived here. -/
theorem circle_stochastic : circle.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [circle]
    split_ifs <;> norm_num
  · simp [circle]

-- One step on the circle.
private lemma circle_step (a : Fin 2) (W : Fin 6 → ℝ) (s : Fin 6) :
    policyBellman circle γ (fun _ => a) W s = circle.reward s a + γ * W (s + 1) := by
  simp [policyBellman, qValue, circle]

-- The largest of two values on `Fin 2`.
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1)))

/-- **On a circle of six states where the action $0$ pays $1$ at the states $0, 1, 2$ and the action
$1$ pays $1$ at the states $3, 4, 5$, with $0 < \gamma < 1$, holding each action for $2$ steps is
worse than holding it for $3$ steps from the state $0$ and better from the state $1$, so neither
number of steps is better from every state; from the state $0$ the optimal value and the best value
with actions held for $3$ steps are $1/(1 - \gamma)$, and the best values with actions held for $2$
and $6$ steps are $(1 + \gamma + \gamma^2 + \gamma^4 + \gamma^5)/(1 - \gamma^6)$ and
$(1 + \gamma + \gamma^2)/(1 - \gamma^6)$; from the state $1$ the best values with actions held for
$3$ and $2$ steps are $(1 + \gamma)(1 + \gamma^3)/(1 - \gamma^6)$ and
$(1 + \gamma + \gamma^2 + \gamma^3 + \gamma^4)/(1 - \gamma^6)$.** Take the states $0, \dots, 5$ and
the actions $0$ and $1$; every action moves from the state $s$ to $s + 1$ modulo $6$; the reward is
$1$ for the action $0$ at the states $0, 1, 2$ and for the action $1$ at the states $3, 4, 5$, and
$0$ otherwise. Let $0 < \gamma < 1$, $V^*$ the optimal value and $V_k$ the best value with actions
held for $k$ steps, the unique solution of $V_k(s) = \max_a (T_a^k V_k)(s)$ with
$T_a V(s) = r(s, a) + \gamma V(s + 1)$. Then:

1. $V^*(0) = 1/(1 - \gamma)$;
2. $V_3(0) = 1/(1 - \gamma)$;
3. $V_2(0) = (1 + \gamma + \gamma^2 + \gamma^4 + \gamma^5)/(1 - \gamma^6)$;
4. $V_6(0) = (1 + \gamma + \gamma^2)/(1 - \gamma^6)$;
5. $V_2(0) < V_3(0)$;
6. $V_3(1) = (1 + \gamma)(1 + \gamma^3)/(1 - \gamma^6)$;
7. $V_2(1) = (1 + \gamma + \gamma^2 + \gamma^3 + \gamma^4)/(1 - \gamma^6)$;
8. $V_3(1) < V_2(1)$.

Source: derived here. -/
theorem more_often_can_be_worse (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    optimalValue circle γ circle_stochastic hγ0.le hγ1 0 = 1 / (1 - γ) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 0 = 1 / (1 - γ) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 0 =
      (1 + γ + γ ^ 2 + γ ^ 4 + γ ^ 5) / (1 - γ ^ 6) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 6 (by norm_num) 0 =
      (1 + γ + γ ^ 2) / (1 - γ ^ 6) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 0 <
      heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 0 ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 1 =
      (1 + γ) * (1 + γ ^ 3) / (1 - γ ^ 6) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 1 =
      (1 + γ + γ ^ 2 + γ ^ 3 + γ ^ 4) / (1 - γ ^ 6) ∧
    heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 1 <
      heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have h6 : 0 < 1 - γ ^ 6 := by
    have : γ ^ 6 < 1 := pow_lt_one₀ hγ0.le hγ1 (by norm_num)
    linarith
  -- the optimal value is `1/(1 - γ)` everywhere
  have hopt : optimalValue circle γ circle_stochastic hγ0.le hγ1 = fun _ => 1 / (1 - γ) := by
    refine (eq_optimalValue_of_bellman_eq circle_stochastic hγ0.le hγ1 (funext fun s => ?_)).symm
    simp only [bellman, sup'_fin_two]
    have e : ∀ a, qValue circle γ (fun _ => 1 / (1 - γ)) s a =
        circle.reward s a + γ * (1 / (1 - γ)) := fun a => circle_step a _ s
    rw [e, e]
    have hr : max (circle.reward s 0) (circle.reward s 1) = 1 := by
      fin_cases s <;> simp [circle]
    rw [max_add_add_right, hr]
    field_simp
    ring
  have hopt0 : optimalValue circle γ circle_stochastic hγ0.le hγ1 0 = 1 / (1 - γ) := by
    rw [hopt]
  -- the values held for 3 steps
  have h3 : heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 0 = 1 / (1 - γ) := by
    obtain ⟨hfix, -, -, -, hle⟩ := deciding_more_often circle_stochastic hγ0.le hγ1
      (k := 3) (by norm_num)
    set V := heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num)
    have a0 : 1 + γ * (1 + γ * (1 + γ * V 3)) ≤ V 0 := by
      rw [hfix 0]
      refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ (0 : Fin 2)))
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp [circle]
    have a3 : 1 + γ * (1 + γ * (1 + γ * V 0)) ≤ V 3 := by
      rw [hfix 3]
      refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ (1 : Fin 2)))
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp [circle]
    have hup : V 0 ≤ 1 / (1 - γ) := hopt0 ▸ hle 0
    refine le_antisymm hup ?_
    rw [div_le_iff₀ h1γ]
    have hγ3 : 0 ≤ γ ^ 3 := by positivity
    have key : (1 + γ + γ ^ 2) * (1 + γ ^ 3) ≤ V 0 * (1 - γ ^ 6) := by nlinarith
    have hpos : 0 < (1 + γ + γ ^ 2) * (1 + γ ^ 3) := by positivity
    nlinarith
  -- the values held for 2 steps along the states `0, 2, 4`
  have h2 : heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 0 =
      (1 + γ + γ ^ 2 + γ ^ 4 + γ ^ 5) / (1 - γ ^ 6) := by
    obtain ⟨hfix, -⟩ := deciding_more_often circle_stochastic hγ0.le hγ1 (k := 2) (by norm_num)
    set V := heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num)
    have e0 : V 0 = 1 + γ + γ ^ 2 * V 2 := by
      rw [hfix 0, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_left (by nlinarith)]
      ring
    have e2 : V 2 = 1 + γ ^ 2 * V 4 := by
      rw [hfix 2, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_left (by nlinarith)]
      ring
    have e4 : V 4 = 1 + γ + γ ^ 2 * V 0 := by
      rw [hfix 4, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_right (by nlinarith)]
      ring
    rw [eq_div_iff h6.ne']
    rw [e2, e4] at e0
    linear_combination e0
  -- the values held for 6 steps
  have h6v : heldValue circle γ circle_stochastic hγ0.le hγ1 6 (by norm_num) 0 =
      (1 + γ + γ ^ 2) / (1 - γ ^ 6) := by
    obtain ⟨hfix, -⟩ := deciding_more_often circle_stochastic hγ0.le hγ1 (k := 6) (by norm_num)
    set V := heldValue circle γ circle_stochastic hγ0.le hγ1 6 (by norm_num)
    have hγ3 : γ ^ 3 ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have hd : 0 ≤ (1 - γ ^ 3) * (1 + γ + γ ^ 2) :=
      mul_nonneg (sub_nonneg.2 hγ3) (by positivity)
    have e0 : V 0 = 1 + γ + γ ^ 2 + γ ^ 6 * V 0 := by
      nth_rewrite 1 [hfix 0]
      rw [sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_left (by nlinarith)]
      ring
    rw [eq_div_iff h6.ne']
    linear_combination e0
  -- from the state 1, holding for 3 steps
  have h31 : heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num) 1 =
      (1 + γ) * (1 + γ ^ 3) / (1 - γ ^ 6) := by
    obtain ⟨hfix, -⟩ := deciding_more_often circle_stochastic hγ0.le hγ1 (k := 3) (by norm_num)
    set V := heldValue circle γ circle_stochastic hγ0.le hγ1 3 (by norm_num)
    have hγ2 : γ ^ 2 ≤ 1 + γ := by nlinarith
    have e1 : V 1 = 1 + γ + γ ^ 3 * V 4 := by
      rw [hfix 1, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_left (by nlinarith)]
      ring
    have e4 : V 4 = 1 + γ + γ ^ 3 * V 1 := by
      rw [hfix 4, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_right (by nlinarith)]
      ring
    rw [eq_div_iff h6.ne']
    rw [e4] at e1
    linear_combination e1
  -- from the state 1, holding for 2 steps
  have h21 : heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num) 1 =
      (1 + γ + γ ^ 2 + γ ^ 3 + γ ^ 4) / (1 - γ ^ 6) := by
    obtain ⟨hfix, -⟩ := deciding_more_often circle_stochastic hγ0.le hγ1 (k := 2) (by norm_num)
    set V := heldValue circle γ circle_stochastic hγ0.le hγ1 2 (by norm_num)
    have e1 : V 1 = 1 + γ + γ ^ 2 * V 3 := by
      rw [hfix 1, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_left (by nlinarith)]
      ring
    have e3 : V 3 = 1 + γ + γ ^ 2 * V 5 := by
      rw [hfix 3, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_right (by nlinarith)]
      ring
    have e5 : V 5 = 1 + γ ^ 2 * V 1 := by
      rw [hfix 5, sup'_fin_two]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, circle_step]
      simp only [circle]
      norm_num
      rw [max_eq_right (by nlinarith)]
      ring
    rw [eq_div_iff h6.ne']
    rw [e3, e5] at e1
    linear_combination e1
  refine ⟨hopt0, h3, h2, h6v, ?_, h31, h21, ?_⟩
  · rw [h2, h3, div_lt_div_iff₀ h6 h1γ]
    have hγ3 : 0 < γ ^ 3 := by positivity
    nlinarith
  · rw [h31, h21, div_lt_div_iff_of_pos_right h6]
    have hγ2 : 0 < γ ^ 2 := by positivity
    nlinarith

end Cslib.Algorithms.Lean.MarkovDecision.HeldActions
