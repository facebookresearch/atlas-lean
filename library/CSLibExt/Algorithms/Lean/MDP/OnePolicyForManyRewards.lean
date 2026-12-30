/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import MathlibExt.GameTheory.ZeroSumMinimax
public import Mathlib.Algebra.BigOperators.Field
import CSLibExt.Algorithms.Lean.MDP.PolicyIteration
import MathlibExt.Computability.YaoMinimax
import MathlibExt.Probability.FiniteProbability

/-!
# One policy for several rewards

An agent has to act before it knows which of $K$ tasks it is given: the same process can carry $K$
rewards, and one policy has to serve for all of them. How much of each optimum can one policy
promise?

A finite Markov decision process with transition probabilities $P(s, a, s')$, nonnegative and
summing to $1$ over $s'$, and a discount $0 \le \gamma < 1$ carries $K \ge 1$ rewards
$r_1, \dots, r_K$, the tasks. The task is fixed before the episode and unknown to the agent, who
sees the states and its own actions but not the rewards. $V_k^\sigma$ is the value of a
deterministic stationary policy $\sigma$ in the task $k$, and $V_k^*$ the optimal value of the task
$k$, which no history-dependent randomized policy exceeds. A mixture draws one of finitely many
deterministic stationary policies $\pi_j$ with probability $w_j$, once at the start of the episode
and without knowing the task, and keeps it; its value in the task $k$ is the mean
$\sum_j w_j V_k^{\pi_j}$ of their values, taken here as the definition. A draw at every step is
another policy, possibly with another value. The theorems on general processes hold for $K$
processes on the same states and actions whose transitions may differ.

* `mixValue`: the value of a mixture.
* `mul_optimalValue_le_mixValue`: for nonnegative rewards, the mixture that draws an optimal policy
  of the task $k$ with probability $w_k$ gets at least $w_k V_k^*$ in every task $k$ and every
  state; with $w_k = 1/K$ it gets at least $1/K$ of every optimum.
* `exists_mul_le_mixValue`, `exists_mixValue_unitTask_lt`: for mixtures of deterministic stationary
  policies drawn once at the start, shares $c_k \ge 0$ can be promised in every process with
  nonnegative rewards if and only if $\sum_k c_k \le 1$. If $\sum_k c_k \le 1$, a mixture of optimal
  policies gets them; if $\sum_k c_k > 1$, every mixture misses one of them in the process with one
  state whose action $k$ pays $1$ in the task $k$ and $0$ in the others.
* `exists_discountedValue_unitTask_lt`, `exists_discountedValue_unitTask_le`,
  `exists_mixValue_unitTask_le`: in this process even every history-dependent randomized policy that
  does not see the rewards misses one of the shares when $\sum_k c_k > 1$, and every such policy and
  every mixture gets at most $1/K$ of the optimum of some task, since the discounted frequencies of
  the $K$ actions sum to $1/(1 - \gamma)$.
* `optimalValue_sub_mixValue_le`: for rewards of any sign, the mixture of optimal policies with
  probabilities $w_j$ loses at most $(1 - w_k)(V_k^* - m_k)$ in the task $k$, where $m_k$ is at most
  the value of every deterministic stationary policy in the task $k$, for instance their minimum;
  for $w_j = 1/K$ the loss is at most $(1 - 1/K)(V_k^* - m_k)$; in the process above with $K = 3$
  tasks, uniform weights and $m_k = 0$, its least policy value, the loss equals this bound (tests).
* `exists_saddle_share`, `exists_share_le`: for nonnegative rewards and positive optima at a state
  $s_0$, the best share of all optima that a mixture can promise is the value $v$ of the finite
  matrix game whose rows are the deterministic stationary policies $\sigma$, whose columns are the
  tasks $k$ and whose payoffs are $V_k^\sigma(s_0)/V_k^*(s_0)$; some mixture gets at least
  $v V_k^*(s_0)$ in every task, no mixture gets more than $v V_k^*(s_0)$ in every task, and
  $1/K \le v \le 1$.
* `twoTasks_best_share`: with two tasks and one state, where three actions pay $(1, 0)$, $(0, 1)$
  and $(3/4, 3/4)$, the third action, best for neither task, gets $3/4$ of both optima, the even
  mixture of the two optimal actions gets $1/2$, and no mixture gets more than $3/4$ of both.

**Reading.** For nonnegative rewards and a task unknown to the agent, a mixture of optimal policies
drawn once at the start can promise $1/K$ of every optimum. In the process with one state and one
paying action per task, no policy that sees only the states and its own actions promises more, not
even a history-dependent randomized one. A policy that is good in several tasks helps, as the third
action in the example with two tasks. The draw is made once and kept.

**Not claimed:** that the tasks are equally likely, or any general result on policies that see the
rewards or otherwise learn the task while acting.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Annalen 100 (1928), 295–320 (not
  read; unverified).
* M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), 171–176 (not read; unverified).
* Puterman, *Markov Decision Processes*, Wiley, 1994, Section 6.3 (not read; unverified).
* Bellman 1957 (not read; unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent randomized policies, values
  and the goal (1.1)) and Theorem 1.7 (§1.1.3) (not read; unverified).
* S. Arora and B. Barak, *Computational Complexity*, web draft of 2007-01-08, Section 11.6 (not
  read; unverified).
* Haolin Liu, open preprint arXiv:2012.01269v1, 2 December 2020, §4, Theorem 1, p. 3, part (2) of
  the value and strategy statements (strict same-sign case) (not read; unverified).
* E. Hazan, S. M. Kakade, K. Singh and A. Van Soest, *Provably Efficient Maximum Entropy
  Exploration*, International Conference on Machine Learning (ICML), 2019 (arXiv:1812.02690),
  Section 2, p. 3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.OnePolicyForManyRewards

open Cslib.Algorithms.Lean.MarkovDecision Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {γ : ℝ}

/-- **Value of a mixture of policies drawn once.** For a finite Markov decision process with
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, a discount
$0 \le \gamma < 1$, finitely many deterministic stationary policies $\pi_j$ and real weights $w_j$,
the value of the mixture at the state $s$ is

$$\sum_j w_j V^{\pi_j}(s),$$

where $V^{\pi_j}$ is the value of $\pi_j$. The sum is zero for an empty family; arbitrary real
weights give a weighted sum, not necessarily a policy value.

Source: the policy that draws one of finitely many stationary policies at the start of the episode
and keeps it is the mixture of E. Hazan, S. M. Kakade, K. Singh and A. Van Soest, *Provably
Efficient Maximum Entropy Exploration*, International Conference on Machine Learning (ICML), 2019
(arXiv:1812.02690), Section 2, p. 3; the weighted sum of the values is the form used here. -/
noncomputable def mixValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {J : Type*} [Fintype J] (w : J → ℝ) (π : J → S → A) (s : S) : ℝ :=
  ∑ j, w j * policyValue M γ hM hγ0 hγ1 (π j) s

omit [Fintype A] [Nonempty A] in
/-- Nonnegative rewards give nonnegative values: `0` lies below its Bellman image. -/
private theorem policyValue_nonneg {N : MDP S A ℝ} (hN : N.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ N.reward s a) (σ : S → A) (s : S) : 0 ≤ policyValue N γ hN hγ0 hγ1 σ s :=
  le_policyValue_of_le_policyBellman hN hγ0 hγ1 σ (V := 0)
    (fun s ↦ by simpa [policyBellman, qValue] using hr s (σ s)) s

variable {ι : Type*} [Fintype ι] {M : ι → MDP S A ℝ} (hM : ∀ k, (M k).Stochastic)
  (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- **For nonnegative rewards and weights $w_j \ge 0$ on optimal policies $\pi_j$ of the tasks $j$,
the weighted sum of their values is at least $w_k$ times the optimum of every task $k$, in every
state; for probabilities $w_j$ it is the value of the mixture that draws $\pi_j$ with probability
$w_j$.** Let $K \ge 1$ processes $M_1, \dots, M_K$, the tasks, have the same finite set of states
and the same finite, nonempty set of actions, transition probabilities $P_k(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$, and real rewards $r_k(s, a)$, and let $0 \le \gamma < 1$. For
a deterministic stationary policy $\sigma$, $V_k^\sigma$ is its value in the task $k$, and $V_k^*$
is the optimal value of the task $k$. Assume that every reward is nonnegative, and let $\pi_k$ be a
deterministic stationary policy optimal in the task $k$: $V_k^{\pi_k} = V_k^*$. Then for weights
$w_k \ge 0$, every task $k$ and every state $s$,

$$w_k V_k^*(s) \le \sum_j w_j V_k^{\pi_j}(s).$$

With $w_k = 1/K$ the mixture of the optimal policies gets at least $1/K$ of every optimum.

Source: derived here. -/
theorem mul_optimalValue_le_mixValue (hr : ∀ k s a, 0 ≤ (M k).reward s a) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) {π : ι → S → A}
    (hπ : ∀ k, policyValue (M k) γ (hM k) hγ0 hγ1 (π k) = optimalValue (M k) γ (hM k) hγ0 hγ1)
    (k : ι) (s : S) :
    w k * optimalValue (M k) γ (hM k) hγ0 hγ1 s ≤ mixValue (M k) γ (hM k) hγ0 hγ1 w π s := by
  rw [← hπ k]
  exact single_le_sum (f := fun j ↦ w j * policyValue (M k) γ (hM k) hγ0 hγ1 (π j) s)
    (fun j _ ↦ mul_nonneg (hw j) (policyValue_nonneg (hM k) hγ0 hγ1 (hr k) _ s)) (mem_univ k)

/-- **For nonnegative rewards and shares $c_k \ge 0$ with $\sum_k c_k \le 1$, some mixture of
deterministic stationary policies gets at least $c_k$ times the optimum of every task $k$, in every
state.** Let $K \ge 1$ processes $M_1, \dots, M_K$, the tasks, have the same finite set of states
and the same finite, nonempty set of actions, transition probabilities $P_k(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$, and real rewards $r_k(s, a)$, and let $0 \le \gamma < 1$. For
a deterministic stationary policy $\sigma$, $V_k^\sigma$ is its value in the task $k$, and $V_k^*$
is the optimal value of the task $k$. Assume that every reward is nonnegative. Then there are
probabilities $w_k$ and deterministic stationary policies $\pi_k$ with
$c_k V_k^*(s) \le \sum_j w_j V_k^{\pi_j}(s)$ for every task $k$ and every state $s$.

Source: derived here, except that for one task and $c_1 = 1$ it follows from the fact that a policy
greedy for the optimal value attains it: Puterman, *Markov Decision Processes*, Wiley, 1994, Section
6.3 (not read; unverified); Bellman 1957 (not read; unverified). -/
theorem exists_mul_le_mixValue (hr : ∀ k s a, 0 ≤ (M k).reward s a) {c : ι → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∑ k, c k ≤ 1) [Nonempty ι] :
    ∃ (w : ι → ℝ) (π : ι → S → A), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∀ k s, c k * optimalValue (M k) γ (hM k) hγ0 hγ1 s ≤
        mixValue (M k) γ (hM k) hγ0 hγ1 w π s := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun k ↦ c k + (1 - ∑ j, c j) / Fintype.card ι,
    fun k ↦ greedy (M k) γ (optimalValue (M k) γ (hM k) hγ0 hγ1), fun k ↦ ?_, ?_, fun k s ↦ ?_⟩
  · have := div_nonneg (sub_nonneg.2 hc1) hK.le
    linarith [hc0 k]
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  · have hπ : ∀ j, policyValue (M j) γ (hM j) hγ0 hγ1
        (greedy (M j) γ (optimalValue (M j) γ (hM j) hγ0 hγ1)) =
        optimalValue (M j) γ (hM j) hγ0 hγ1 := fun j ↦ policyValue_greedy (hM j) hγ0 hγ1
    have h1 := mul_optimalValue_le_mixValue hM hγ0 hγ1 hr
      (w := fun k ↦ c k + (1 - ∑ j, c j) / Fintype.card ι)
      (fun k ↦ by have := div_nonneg (sub_nonneg.2 hc1) hK.le; linarith [hc0 k]) hπ k s
    have hV : 0 ≤ optimalValue (M k) γ (hM k) hγ0 hγ1 s := by
      rw [← hπ k]; exact policyValue_nonneg (hM k) hγ0 hγ1 (hr k) _ s
    refine le_trans ?_ h1
    have := div_nonneg (sub_nonneg.2 hc1) hK.le
    nlinarith

/-- **For rewards of any sign, the mixture that draws an optimal policy of the task $j$ with the
probability $w_j$ loses at most $(1 - w_k)(V_k^*(s) - m)$ in the task $k$ at the state $s$, where
$m$ is at most the value at $s$ of every deterministic stationary policy in the task $k$.** Let
$K \ge 1$ processes $M_1, \dots, M_K$, the tasks, have the same finite set of states and the same
finite, nonempty set of actions, transition probabilities $P_k(s, a, s')$ that are nonnegative and
sum to $1$ over $s'$, and real rewards $r_k(s, a)$, and let $0 \le \gamma < 1$. For a deterministic
stationary policy $\sigma$, $V_k^\sigma$ is its value in the task $k$, and $V_k^*$ is the optimal
value of the task $k$. Let $w_j$ be probabilities, let $\pi_j$ be a deterministic stationary policy
optimal in the task $j$, let $k$ be a task, $s$ a state and $m$ a real number with
$m \le V_k^\sigma(s)$ for every deterministic stationary policy $\sigma$. Then

$$V_k^*(s) - \sum_j w_j V_k^{\pi_j}(s) \le (1 - w_k)\,(V_k^*(s) - m).$$

For $w_j = 1/K$ and $m = \min_\sigma V_k^\sigma(s)$ the loss is at most
$(1 - 1/K)(V_k^*(s) - \min_\sigma V_k^\sigma(s))$.

Source: derived here. -/
theorem optimalValue_sub_mixValue_le {w : ι → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {π : ι → S → A}
    (hπ : ∀ k, policyValue (M k) γ (hM k) hγ0 hγ1 (π k) = optimalValue (M k) γ (hM k) hγ0 hγ1)
    (k : ι) (s : S) {m : ℝ} (hm : ∀ σ : S → A, m ≤ policyValue (M k) γ (hM k) hγ0 hγ1 σ s) :
    optimalValue (M k) γ (hM k) hγ0 hγ1 s - mixValue (M k) γ (hM k) hγ0 hγ1 w π s ≤
      (1 - w k) * (optimalValue (M k) γ (hM k) hγ0 hγ1 s - m) := by
  have h := single_le_sum (f := fun j ↦ w j * (policyValue (M k) γ (hM k) hγ0 hγ1 (π j) s - m))
    (fun j _ ↦ mul_nonneg (hw0 j) (sub_nonneg.2 (hm _))) (mem_univ k)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, hπ k] at h
  unfold mixValue
  linarith

/-- The weighted shares of a mixture, as a mixture of the weighted shares of its policies. -/
private theorem sum_mul_share (lam : ι → ℝ) (s₀ : S) {J : Type*} [Fintype J] (w : J → ℝ)
    (π : J → S → A) :
    ∑ k, lam k * (mixValue (M k) γ (hM k) hγ0 hγ1 w π s₀ / optimalValue (M k) γ (hM k) hγ0 hγ1 s₀)
      = ∑ j, w j * ∑ k, lam k * (policyValue (M k) γ (hM k) hγ0 hγ1 (π j) s₀ /
        optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) := by
  simp only [mixValue, Finset.sum_div, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

open Matrix in
/-- A saddle point of the game of the ratios of values, with no condition on the optima. -/
private theorem exists_saddle_core [DecidableEq S] [Nonempty ι] (s₀ : S) :
    ∃ (p : (S → A) → ℝ) (lam : ι → ℝ) (v : ℝ), (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
      (∀ k, v ≤ mixValue (M k) γ (hM k) hγ0 hγ1 p id s₀ /
        optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) ∧
      (∀ σ, ∑ k, lam k * (policyValue (M k) γ (hM k) hγ0 hγ1 σ s₀ /
        optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) ≤ v) := by
  classical
  set B : (S → A) → ι → ℝ := fun σ k ↦ policyValue (M k) γ (hM k) hγ0 hγ1 σ s₀ /
    optimalValue (M k) γ (hM k) hγ0 hγ1 s₀ with hB
  set e₁ := Fintype.equivFin (S → A)
  set e₂ := Fintype.equivFin ι
  set G : Matrix (Fin (Fintype.card (S → A))) (Fin (Fintype.card ι)) ℝ :=
    Matrix.of fun i j ↦ B (e₁.symm i) (e₂.symm j) with hG
  obtain ⟨p₀, q₀, hp, hq⟩ := matrixGame_exists_isSaddlePointOn Fintype.card_pos Fintype.card_pos G
  refine ⟨fun σ ↦ p₀.weights (e₁ σ), fun k ↦ q₀.weights (e₂ k),
    p₀.weights ⬝ᵥ (G *ᵥ q₀.weights), fun σ ↦ p₀.nonneg (e₁ σ), ?_, fun k ↦ q₀.nonneg (e₂ k), ?_,
    fun k ↦ ?_, fun σ ↦ ?_⟩
  · rw [e₁.sum_comp (fun i ↦ p₀.weights i), p₀.total_of_fintype]
  · rw [e₂.sum_comp (fun i ↦ q₀.weights i), q₀.total_of_fintype]
  · refine (hq (Convexity.StdSimplex.single (e₂ k))).trans (le_of_eq ?_)
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_pi_single, Matrix.mulVec_single_one,
      dotProduct, mixValue, sum_div, ← e₁.symm.sum_comp]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [hG, hB, mul_div_assoc]
  · refine le_trans (le_of_eq ?_) (hp (Convexity.StdSimplex.single (e₁ σ)))
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_pi_single, single_one_dotProduct,
      mulVec, dotProduct, ← e₂.symm.sum_comp]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [hG, hB, mul_comm]

/-- **For $K\ge1$ finite tasks on common states and nonempty common actions, $0\le\gamma<1$,
nonnegative rewards and positive optima at $s_0$, the best common share at $s_0$ over mixtures of
deterministic stationary policies is a matrix game value $v$ with $1/K\le v\le1$.** Let $K \ge 1$
processes $M_1, \dots, M_K$, the tasks, have the same finite set of states and the same finite,
nonempty set of actions, transition probabilities $P_k(s, a, s')$ that are nonnegative and sum to
$1$ over $s'$, and real rewards $r_k(s, a)$, and let $0 \le \gamma < 1$. For a deterministic
stationary policy $\sigma$, $V_k^\sigma$ is its value in the task $k$, and $V_k^*$ is the optimal
value of the task $k$. Assume that every reward is nonnegative and that $V_k^*(s_0) > 0$ for every
task $k$. Consider the matrix game whose rows are the deterministic stationary policies $\sigma$,
whose columns are the tasks $k$ and whose payoffs are the shares $V_k^\sigma(s_0)/V_k^*(s_0)$. Then
there are a probability $p$ on the deterministic stationary policies, a probability $\lambda$ on the
tasks and a real number $v$ with

1. $\sum_\sigma p(\sigma) V_k^\sigma(s_0) \ge v V_k^*(s_0)$ for every task $k$;
2. $\sum_k \lambda_k V_k^\sigma(s_0)/V_k^*(s_0) \le v$ for every deterministic stationary policy
   $\sigma$;
3. $1/K \le v \le 1$.

By item 2, every mixture has a task in which it gets at most $v$ times the optimum, so $v$ is the
largest share that a mixture promises to all tasks, and also the least, over the probabilities
$\lambda$ on the tasks, of the largest $\lambda$-weighted share of a deterministic stationary
policy.

Source: derived here, except that items 1 and 2 are the minimax theorem for the finite matrix game
of the shares: J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Annalen 100 (1928),
295–320 (not read; unverified); M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958),
171–176 (not read; unverified). -/
theorem exists_saddle_share [DecidableEq S] [Nonempty ι] (hr : ∀ k s a, 0 ≤ (M k).reward s a)
    (s₀ : S) (hpos : ∀ k, 0 < optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) :
    ∃ (p : (S → A) → ℝ) (lam : ι → ℝ) (v : ℝ), (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
      (∀ k, v ≤ mixValue (M k) γ (hM k) hγ0 hγ1 p id s₀ /
        optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) ∧
      (∀ σ, ∑ k, lam k * (policyValue (M k) γ (hM k) hγ0 hγ1 σ s₀ /
        optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) ≤ v) ∧
      1 / Fintype.card ι ≤ v ∧ v ≤ 1 := by
  obtain ⟨p, lam, v, hp0, hp1, hl0, hl1, hcol, hrow⟩ := exists_saddle_core hM hγ0 hγ1 s₀
  refine ⟨p, lam, v, hp0, hp1, hl0, hl1, hcol, hrow, ?_, ?_⟩
  · have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    set π : ι → S → A := fun k ↦ greedy (M k) γ (optimalValue (M k) γ (hM k) hγ0 hγ1)
    have hπ : ∀ j, policyValue (M j) γ (hM j) hγ0 hγ1 (π j) =
        optimalValue (M j) γ (hM j) hγ0 hγ1 := fun j ↦ policyValue_greedy (hM j) hγ0 hγ1
    have hshare : ∀ k, 1 / (Fintype.card ι : ℝ) ≤ mixValue (M k) γ (hM k) hγ0 hγ1
        (fun _ ↦ 1 / (Fintype.card ι : ℝ)) π s₀ / optimalValue (M k) γ (hM k) hγ0 hγ1 s₀ := by
      intro k
      rw [le_div_iff₀ (hpos k)]
      have := mul_optimalValue_le_mixValue hM hγ0 hγ1 hr (w := fun _ ↦ 1 / (Fintype.card ι : ℝ))
        (fun _ ↦ by positivity) hπ k s₀
      linarith
    calc 1 / (Fintype.card ι : ℝ) = ∑ k, lam k * (1 / (Fintype.card ι : ℝ)) := by
          rw [← sum_mul, hl1, one_mul]
      _ ≤ ∑ k, lam k * (mixValue (M k) γ (hM k) hγ0 hγ1 (fun _ ↦ 1 / (Fintype.card ι : ℝ)) π s₀ /
            optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hshare k) (hl0 k)
      _ = ∑ j, 1 / (Fintype.card ι : ℝ) * ∑ k, lam k *
            (policyValue (M k) γ (hM k) hγ0 hγ1 (π j) s₀ /
              optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) :=
          sum_mul_share hM hγ0 hγ1 lam s₀ _ π
      _ ≤ ∑ j : ι, 1 / (Fintype.card ι : ℝ) * v :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hrow _) (by positivity)
      _ = v := by
          rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
          field_simp
  · obtain ⟨k⟩ := ‹Nonempty ι›
    refine (hcol k).trans ?_
    rw [div_le_one (hpos k)]
    calc ∑ σ, p σ * policyValue (M k) γ (hM k) hγ0 hγ1 (id σ) s₀ ≤
          ∑ σ, p σ * optimalValue (M k) γ (hM k) hγ0 hγ1 s₀ := sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (policyValue_le_optimalValue (hM k) hγ0 hγ1 σ s₀) (hp0 σ)
      _ = _ := by rw [← sum_mul, hp1, one_mul]

/-- **If weights $\lambda_k \ge 0$ summing to $1$ give every deterministic stationary policy a
weighted ratio of values to optima at most $v$ at a state $s_0$, every mixture has a task in which
its ratio at $s_0$ is at most $v$.** Let $K \ge 1$ processes $M_1, \dots, M_K$, the tasks, have the
same finite set of states and the same finite, nonempty set of actions, transition probabilities
$P_k(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and real rewards $r_k(s, a)$, and let
$0 \le \gamma < 1$. For a deterministic stationary policy $\sigma$, $V_k^\sigma$ is its value in the
task $k$, and $V_k^*$ is the optimal value of the task $k$. Let $s_0$ be a state, $\lambda_k \ge 0$
weights with $\sum_k \lambda_k = 1$ and $v$ a real number with
$\sum_k \lambda_k V_k^\sigma(s_0)/V_k^*(s_0) \le v$ for every deterministic stationary policy
$\sigma$. Then for every mixture of deterministic stationary policies $\pi_j$ with probabilities
$w_j$ there is a task $k$ with

$$\frac{\sum_j w_j V_k^{\pi_j}(s_0)}{V_k^*(s_0)} \le v.$$

Here $x/0 = 0$. For nonnegative rewards and positive optima at $s_0$ these ratios are the shares of
the optima, between $0$ and $1$; in general they are only ratios.

Source: The lower-bound form of Yao's principle applied to the negatives of the ratios, with tasks
as inputs and deterministic stationary policies as algorithms: S. Arora and B. Barak, *Computational
Complexity*, web draft of 2007-01-08, Section 11.6 (not read; unverified). -/
theorem exists_share_le {lam : ι → ℝ} (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∑ k, lam k = 1) (s₀ : S)
    {v : ℝ} (hv : ∀ σ, ∑ k, lam k * (policyValue (M k) γ (hM k) hγ0 hγ1 σ s₀ /
      optimalValue (M k) γ (hM k) hγ0 hγ1 s₀) ≤ v)
    {J : Type*} [Fintype J] {w : J → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (π : J → S → A) :
    ∃ k, mixValue (M k) γ (hM k) hγ0 hγ1 w π s₀ /
      optimalValue (M k) γ (hM k) hγ0 hγ1 s₀ ≤ v := by
  obtain ⟨k, hk⟩ := MathlibExt.Computability.YaoMinimax.exists_le_expectedCost
    (fun j k ↦ -(policyValue (M k) γ (hM k) hγ0 hγ1 (π j) s₀ /
      optimalValue (M k) γ (hM k) hγ0 hγ1 s₀)) (c := -v)
    { weights := Finsupp.equivFunOnFinite.symm lam
      nonneg := hl0
      total := by rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simpa using hl1 }
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := hw0
      total := by rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simpa using hw1 }
    (fun j ↦ by simpa using hv (π j))
  refine ⟨k, ?_⟩
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, mul_neg, sum_neg_distrib,
    neg_le_neg_iff] at hk
  simpa only [mixValue, Finset.sum_div, mul_div_assoc] using hk

omit hM hγ0 hγ1

/-! ### One state, one action per task -/

omit [Fintype A] [Nonempty A] in
/-- With one state, the value of a policy is its reward divided by `1 - γ`. -/
private theorem policyValue_unit {N : MDP Unit A ℝ} (hN : N.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (σ : Unit → A) :
    policyValue N γ hN hγ0 hγ1 σ () = N.reward () (σ ()) / (1 - γ) := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have hp : ∀ a, N.prob () a () = 1 := fun a ↦ by simpa using hN.2 () a
  refine (congrFun (eq_policyValue_of_policyBellman_eq hN hγ0 hγ1 σ
    (V := fun _ ↦ N.reward () (σ ()) / (1 - γ)) ?_) ()).symm
  funext u
  simp only [policyBellman, qValue, Fintype.sum_unique, hp]
  field_simp
  ring

/-- With one state, the optimal value is the largest reward divided by `1 - γ`. -/
private theorem optimalValue_unit {N : MDP Unit A ℝ} (hN : N.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (b : ℝ) (hb : ∀ a, N.reward () a ≤ b) (a₀ : A) (ha₀ : N.reward () a₀ = b) :
    optimalValue N γ hN hγ0 hγ1 () = b / (1 - γ) := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have hp : ∀ a, N.prob () a () = 1 := fun a ↦ by simpa using hN.2 () a
  refine (congrFun (eq_optimalValue_of_bellman_eq hN hγ0 hγ1 (V := fun _ ↦ b / (1 - γ)) ?_)
    ()).symm
  funext u
  have hq : ∀ a, qValue N γ (fun _ ↦ b / (1 - γ)) u a = N.reward () a + γ * (b / (1 - γ)) :=
    fun a ↦ by simp [qValue, hp]
  have hb' : b / (1 - γ) = b + γ * (b / (1 - γ)) := by field_simp; ring
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
  · rw [hq]
    linarith [hb a]
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_univ a₀))
    rw [hq, ha₀]
    linarith

/-- **One state, one paying action per task.** For a finite set of tasks and a task $k$, the process
with one state whose actions are the tasks, each keeping the state with probability $1$, and in
which the action $k$ pays $1$ and the other actions pay $0$.

Source: introduced here. -/
def unitTask [DecidableEq ι] (k : ι) : MDP Unit ι ℝ where
  reward _ a := if a = k then 1 else 0
  prob _ _ _ := 1

omit [Fintype ι] in
/-- **The process with one state and one paying action per task has transition probabilities.** For
a finite set of tasks and a task $k$, the transition probabilities of the process with one state in
which the action $k$ pays $1$ are nonnegative and sum to $1$.

Source: derived here. -/
theorem stochastic_unitTask [DecidableEq ι] (k : ι) : (unitTask k).Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [unitTask]⟩

/-- **For discount $0\le\gamma<1$ in the one-state process where only action $k$ pays $1$ in task
$k$ and all others pay zero, the weighted value in task $k$ is the total weight on action $k$
divided by $1-\gamma$, and the optimum is $1/(1-\gamma)$.** Let $0 \le \gamma < 1$, and consider the
$K \ge 1$ tasks with one state whose actions are the tasks, each keeping the state with probability
$1$, where the action $j$ pays $1$ in the task $j$ and $0$ in the others; the optimum of every task
is $1/(1 - \gamma)$. For finitely many deterministic stationary policies $\pi_j$ with real weights
$w_j$ and a task $k$, the value of the mixture in the task $k$ is

$$\frac{1}{1 - \gamma} \sum_{j : \pi_j = k} w_j,$$

and the optimal value of the task $k$ is $1/(1 - \gamma)$.

Source: derived here. -/
theorem mixValue_unitTask [DecidableEq ι] [Nonempty ι] (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {J : Type*}
    [Fintype J] (w : J → ℝ) (π : J → Unit → ι) (k : ι) :
    mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () =
        (∑ j ∈ univ.filter (fun j ↦ π j () = k), w j) / (1 - γ) ∧
      optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () = 1 / (1 - γ) := by
  refine ⟨?_, optimalValue_unit _ hγ0 hγ1 1 (fun a ↦ ?_) k (by simp [unitTask])⟩
  · simp only [mixValue, policyValue_unit, unitTask, sum_filter, Finset.sum_div]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp [div_eq_mul_inv]
  · simp only [unitTask]
    split_ifs <;> norm_num

/-- The values of a mixture in the tasks of one state sum to `1 / (1 - γ)`. -/
private theorem sum_mixValue_unitTask [DecidableEq ι] [Nonempty ι] (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {J : Type*} [Fintype J] {w : J → ℝ} (hw1 : ∑ j, w j = 1) (π : J → Unit → ι) :
    ∑ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () = 1 / (1 - γ) := by
  simp only [fun k ↦ (mixValue_unitTask hγ0 hγ1 w π k).1]
  rw [← Finset.sum_div, sum_fiberwise univ (fun j ↦ π j ()) w, hw1]

/-- **For $K\ge1$ one-state tasks with discount $0\le\gamma<1$ and action $j$ paying $1$ only in
task $j$ and zero elsewhere, if $\sum_k c_k>1$ then every weighted combination of deterministic
stationary policies with real weights summing to one gets less than $c_k$ times the optimum in some
task $k$.** Let $0 \le \gamma < 1$, and consider the $K \ge 1$ tasks with one state whose actions
are the tasks, each keeping the state with probability $1$, where the action $j$ pays $1$ in the
task $j$ and $0$ in the others; the optimum of every task is $1/(1 - \gamma)$. Let $\sum_k c_k > 1$.
For finitely many deterministic stationary policies $\pi_j$ with weights $w_j$ summing to $1$ there
is a task $k$ in which the value of the mixture is less than $c_k/(1 - \gamma)$. The weights need
not be nonnegative. Thus $\sum_k c_k \le 1$ is necessary for such a guarantee across all processes
with nonnegative rewards.

Source: derived here, except that for one task and probabilities $w_j$ it follows from the fact that
no policy beats the optimal value: Puterman, *Markov Decision Processes*, Wiley, 1994, Section 6.3
(not read; unverified); Bellman 1957 (not read; unverified); and that for probabilities $w_j$ and
$c_k > 0$ it follows from the value $1/\sum_k c_k$ of the matrix game that pays $1/c_k$ when both
players choose $k$ and $0$ otherwise: Haolin Liu, open preprint arXiv:2012.01269v1, 2 December 2020,
§4, Theorem 1, p. 3, part (2) of the value and strategy statements (strict same-sign case) (not
read; unverified).
-/
theorem exists_mixValue_unitTask_lt [DecidableEq ι] [Nonempty ι] (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ι → ℝ} (hc : 1 < ∑ k, c k) {J : Type*} [Fintype J] {w : J → ℝ} (hw1 : ∑ j, w j = 1)
    (π : J → Unit → ι) :
    ∃ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () <
      c k * optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < 1 / (1 - γ) := by have : 0 < 1 - γ := by linarith
                                    positivity
  have h := sum_le_sum fun k (_ : k ∈ univ) ↦ hcon k
  simp only [fun k ↦ (mixValue_unitTask hγ0 hγ1 w π k).2] at h
  rw [sum_mixValue_unitTask hγ0 hγ1 hw1, ← sum_mul] at h
  nlinarith

/-- **For $K\ge1$ one-state tasks with discount $0\le\gamma<1$ and action $j$ paying $1$ only in
task $j$ and zero elsewhere, every weighted combination of deterministic stationary policies with
real weights summing to one gets at most $1/K$ of some optimum.** Let $0 \le \gamma < 1$, and
consider the $K \ge 1$ tasks with one state whose actions are the tasks, each keeping the state with
probability $1$, where the action $j$ pays $1$ in the task $j$ and $0$ in the others; the optimum of
every task is $1/(1 - \gamma)$. For finitely many deterministic stationary policies $\pi_j$ with
weights $w_j$ summing to $1$ there is a task $k$ in which the value of the mixture is at most
$1/(K(1 - \gamma))$.

Source: derived here, except that for one task and probabilities $w_j$ it follows from the fact that
no policy beats the optimal value: Puterman, *Markov Decision Processes*, Wiley, 1994, Section 6.3
(not read; unverified); Bellman 1957 (not read; unverified); and that for probabilities $w_j$ it
follows from the value $1/K$ of the matrix game that pays $1$ when both players choose the same of
$K$ indices and $0$ otherwise: Haolin Liu, open preprint arXiv:2012.01269v1, 2 December 2020, §4,
Theorem 1, p. 3, part (2) of the value and strategy statements (strict same-sign case) (not read;
unverified). -/
theorem exists_mixValue_unitTask_le [DecidableEq ι] [Nonempty ι] (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {J : Type*} [Fintype J] {w : J → ℝ} (hw1 : ∑ j, w j = 1) (π : J → Unit → ι) :
    ∃ k, mixValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 w π () ≤
      optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () / Fintype.card ι := by
  by_contra hcon
  push Not at hcon
  have h := sum_lt_sum_of_nonempty univ_nonempty fun k (_ : k ∈ univ) ↦ hcon k
  simp only [fun k ↦ (mixValue_unitTask hγ0 hγ1 w π k).2] at h
  rw [sum_mixValue_unitTask hγ0 hγ1 hw1, sum_const, card_univ, nsmul_eq_mul] at h
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [mul_div_cancel₀ _ hK.ne'] at h
  exact lt_irrefl _ h

omit [Fintype ι] in
/-- The masses of the histories do not depend on the task. -/
private theorem law_toReal_unitTask {κ : Type} [DecidableEq κ] [Fintype κ]
    {available : Unit → Set κ} (π : HistoryPolicy available) (k k' : κ) (t : ℕ)
    (h : History Unit κ t) :
    (HistoryPolicy.law (unitTask k) (stochastic_unitTask k) π () t h).toReal =
      (HistoryPolicy.law (unitTask k') (stochastic_unitTask k') π () t h).toReal := by
  have hf : ∀ t (h : History Unit κ t),
      π.factors (unitTask k) t h = π.factors (unitTask k') t h := by
    intro t
    induction t with
    | zero => intro h; rfl
    | succ t ih =>
      intro h
      simp only [HistoryPolicy.factors, ih h.1]
      rfl
  rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.law_toReal_apply, HistoryPolicy.weight,
    HistoryPolicy.weight, hf]

/-- The discounted values of a history-dependent policy in the tasks of one state sum to
`1 / (1 - γ)`. -/
private theorem sum_discountedValue_unitTask {κ : Type} [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {available : Unit → Set κ} (π : HistoryPolicy available) :
    ∑ k, HistoryPolicy.discountedValue (unitTask k) (stochastic_unitTask k) π () γ =
      1 / (1 - γ) := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hE : ∀ t, ∑ k, HistoryPolicy.expectedReward (unitTask k) (stochastic_unitTask k) π () t
      = 1 := by
    intro t
    simp only [HistoryPolicy.expectedReward, law_toReal_unitTask π _ k₀]
    rw [sum_comm]
    have hk : ∀ p : History Unit κ t × (κ × Unit),
        ∑ k, (HistoryPolicy.law (unitTask k₀) (stochastic_unitTask k₀) π () (t + 1) p).toReal *
          (unitTask k).reward (History.last t p.1) p.2.1 =
        (HistoryPolicy.law (unitTask k₀) (stochastic_unitTask k₀) π () (t + 1) p).toReal := by
      intro p
      rw [← mul_sum]
      simp [unitTask]
    simp only [hk]
    exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _
  have hS : ∀ k, Summable fun t ↦
      γ ^ t * HistoryPolicy.expectedReward (unitTask k) (stochastic_unitTask k) π () t := fun k ↦
    (HistoryPolicy.summable_abs_discountedReward (unitTask k) (stochastic_unitTask k) π ()
      (C := 1) hγ0 hγ1 fun s a ↦ by simp only [unitTask]; split_ifs <;> norm_num).of_abs
  simp only [HistoryPolicy.discountedValue]
  rw [← Summable.tsum_finsetSum fun k _ ↦ hS k]
  simp only [← mul_sum, hE, mul_one]
  rw [tsum_geometric_of_lt_one hγ0 hγ1, one_div]

/-- **For $K\ge1$ one-state tasks with discount $0\le\gamma<1$ and action $j$ paying $1$ only in
task $j$ and zero elsewhere, if $\sum_k c_k>1$ then every history-dependent randomized policy
observing only states and its actions gets less than $c_k$ times the optimum in some task $k$.** Let
$0 \le \gamma < 1$, and consider the $K \ge 1$ tasks with one state whose actions are the tasks,
each keeping the state with probability $1$, where the action $j$ pays $1$ in the task $j$ and $0$
in the others; the optimum of every task is $1/(1 - \gamma)$. A history-dependent randomized policy
chooses the law of each action from the earlier states and actions and the current state, not from
the rewards, possibly from a set of available actions; its value in a task is the series of its
discounted expected rewards. Let $\sum_k c_k > 1$. Then for every such policy there is a task $k$ in
which its value is less than $c_k/(1 - \gamma)$: the discounted frequencies of the $K$ actions sum
to $1/(1 - \gamma)$.

Source: derived here, except that for one task it follows from the fact that no history-dependent
randomized policy beats the optimal value: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W.
Sun, *Reinforcement Learning: Theory and Algorithms*, June 27, 2026 draft, §1.1.1 (histories,
history-dependent randomized policies, values and the goal (1.1)) and Theorem 1.7 (§1.1.3) (not
read; unverified). -/
theorem exists_discountedValue_unitTask_lt {κ : Type} [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : κ → ℝ} (hc : 1 < ∑ k, c k) {available : Unit → Set κ}
    (π : HistoryPolicy available) :
    ∃ k, HistoryPolicy.discountedValue (unitTask k) (stochastic_unitTask k) π () γ <
      c k * optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < 1 / (1 - γ) := by have : 0 < 1 - γ := by linarith
                                    positivity
  have h := sum_le_sum fun k (_ : k ∈ univ) ↦ hcon k
  simp only [fun k ↦ (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ k) k).2] at h
  rw [sum_discountedValue_unitTask hγ0 hγ1 π, ← sum_mul] at h
  nlinarith

/-- **For $K\ge1$ one-state tasks with discount $0\le\gamma<1$ and action $j$ paying $1$ only in
task $j$ and zero elsewhere, every history-dependent randomized policy observing only states and its
actions gets at most $1/K$ of some optimum.** Let $0 \le \gamma < 1$, and consider the $K \ge 1$
tasks with one state whose actions are the tasks, each keeping the state with probability $1$, where
the action $j$ pays $1$ in the task $j$ and $0$ in the others; the optimum of every task is $1/(1 -
\gamma)$. For every policy that chooses the law of each action from the earlier states and actions
and the current state, not from the rewards, possibly restricted to sets of available actions, there
is a task $k$ in which its value is at most $1/(K(1 - \gamma))$.

Source: derived here, except that for one task it is that no history-dependent randomized policy
beats the optimal value: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement
Learning: Theory and Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent
randomized policies, values and the goal (1.1)) and Theorem 1.7 (§1.1.3) (not read; unverified). -/
theorem exists_discountedValue_unitTask_le {κ : Type} [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {available : Unit → Set κ} (π : HistoryPolicy available) :
    ∃ k, HistoryPolicy.discountedValue (unitTask k) (stochastic_unitTask k) π () γ ≤
      optimalValue (unitTask k) γ (stochastic_unitTask k) hγ0 hγ1 () / Fintype.card κ := by
  by_contra hcon
  push Not at hcon
  have h := sum_lt_sum_of_nonempty univ_nonempty fun k (_ : k ∈ univ) ↦ hcon k
  simp only [fun k ↦ (mixValue_unitTask hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ k) k).2] at h
  rw [sum_discountedValue_unitTask hγ0 hγ1 π, sum_const, card_univ, nsmul_eq_mul] at h
  have hK : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [mul_div_cancel₀ _ hK.ne'] at h
  exact lt_irrefl _ h

/-! ### Two tasks and a compromise -/

/-- **Two tasks and a compromise.** The two tasks with one state and three actions, each keeping the
state with probability $1$, where the actions pay $1$, $0$ and $3/4$ in the first task and $0$, $1$
and $3/4$ in the second.

Source: introduced here. -/
noncomputable def twoTasks (k : Fin 2) : MDP Unit (Fin 3) ℝ where
  reward _ a := ![![1, 0, 3 / 4], ![0, 1, 3 / 4]] k a
  prob _ _ _ := 1

/-- **The two tasks with a compromise have transition probabilities.** In each of the two tasks with
one state and three actions, the transition probabilities are nonnegative and sum to $1$.

Source: derived here. -/
theorem stochastic_twoTasks (k : Fin 2) : (twoTasks k).Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [twoTasks]⟩

/-- **In two tasks with one state where three actions pay $(1, 0)$, $(0, 1)$ and $(3/4, 3/4)$, the
third action, best for neither task, gets $3/4$ of both optima, the even mixture of the two optimal
actions gets $1/2$, and no mixture gets more than $3/4$ of both.** Let $0 \le \gamma < 1$ and
consider the two tasks with one state and three actions, each keeping the state with probability
$1$, where the actions pay $1$, $0$ and $3/4$ in the first task and $0$, $1$ and $3/4$ in the
second. Then

1. the policy that always takes the third action gets $3/4$ of the optimum in both tasks;
2. the mixture that draws the first or the second action with probability $1/2$ each gets $1/2$ of
   the optimum in both tasks;
3. every mixture of deterministic stationary policies with probabilities gets at most $3/4$ of the
   optimum in some task, since its two shares sum to at most $3/2$.

Source: derived here, except that item 3 follows from the lower-bound form of Yao's principle: S.
Arora and B. Barak, *Computational Complexity*, web draft of 2007-01-08, Section 11.6 (not read;
unverified). -/
theorem twoTasks_best_share (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ k, mixValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 (fun _ : Unit ↦ (1 : ℝ))
      (fun _ _ ↦ 2) () = 3 / 4 * optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 ()) ∧
    (∀ k, mixValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun j _ ↦ Fin.castSucc j) () =
        1 / 2 * optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 ()) ∧
    ∀ {J : Type} [Fintype J] (w : J → ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → ∀ π : J → Unit → Fin 3,
      ∃ k, mixValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 w π () ≤
        3 / 4 * optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 () := by
  have h1 : 0 < 1 - γ := by linarith
  have hopt : ∀ k, optimalValue (twoTasks k) γ (stochastic_twoTasks k) hγ0 hγ1 () =
      1 / (1 - γ) := by
    intro k
    refine optimalValue_unit _ hγ0 hγ1 1 (fun a ↦ ?_) (if k = 0 then 0 else 1) ?_
    · fin_cases k <;> fin_cases a <;> norm_num [twoTasks]
    · fin_cases k <;> norm_num [twoTasks]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun {J} _ w hw0 hw1 π ↦ ?_⟩
  · rw [hopt]
    simp only [mixValue, policyValue_unit, Fintype.sum_unique, one_mul]
    fin_cases k <;> norm_num [twoTasks] <;> ring
  · rw [hopt]
    simp only [mixValue, policyValue_unit, Fin.sum_univ_two]
    fin_cases k <;> norm_num [twoTasks]
  · have hpos : 0 < 1 / (1 - γ) := by positivity
    obtain ⟨k, hk⟩ := exists_share_le (M := twoTasks) stochastic_twoTasks hγ0 hγ1
      (lam := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by norm_num) () (v := 3 / 4) (fun σ ↦ by
        simp only [hopt, policyValue_unit, Fin.sum_univ_two, div_div_div_cancel_right₀ h1.ne']
        generalize σ () = a
        fin_cases a <;> norm_num [twoTasks]) hw0 hw1 π
    refine ⟨k, ?_⟩
    rw [hopt] at hk ⊢
    rwa [div_le_iff₀ hpos] at hk

end Cslib.Algorithms.Lean.MarkovDecision.OnePolicyForManyRewards
