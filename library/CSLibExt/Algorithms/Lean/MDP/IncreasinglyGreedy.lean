/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
import CSLibExt.Algorithms.Lean.MDP.QBellmanComparison

/-!
# Increasingly greedy sequences of policies

For a finite Markov decision process `M : MDP S A ℝ`, a sequence of stochastic policies
`π : ℕ → StochasticPolicy S A` is increasingly greedy with respect to a sequence of Q-functions
`Q : ℕ → S × A → ℝ` when `P^{π (k+1)} Q (k+1) ≥ P^{π k} Q (k+1)` for every `k`, where
`P^π Q = stateActionKernel M π *ᵥ Q` (`IsIncreasinglyGreedy`): each new policy is at least as
greedy as the previous one for the new Q-function.

## Main statements

* `isIncreasinglyGreedy_iff_stochQBellman_le`: for a discount `γ > 0`, the property is
  `T^{π (k+1)} Q (k+1) ≥ T^{π k} Q (k+1)` for every `k`, with `T^π = stochQBellman M γ π`.
* `IsIncreasinglyGreedy.of_expect_le`: for nonnegative transition values, it holds when the
  policy averages compare at every state, `𝔼_{π (k+1)} Q (k+1) ≥ 𝔼_{π k} Q (k+1)`.
* `isIncreasinglyGreedy_of_greedy`: for nonnegative transition values, policies supported on
  the maximizing actions of the Q-functions form an increasingly greedy sequence.

The definition and the first statement need no condition on the transition values; the
inequalities between Q-functions hold at every pair. The tests show that the converse of
`IsIncreasinglyGreedy.of_expect_le` fails (the property constrains only the states that some
pair reaches), that the first statement fails for `γ = 0`, and that sequences of policies
concentrated on minimizing actions, or soft-max policies with a constant parameter, need not be
increasingly greedy.

## References

* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 3.2, Definition 1, and
  Appendix B.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Increasingly greedy sequence of policies.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$ and real transition values $P(x' \mid x, a)$, which need
not be nonnegative or sum to $1$. A sequence $(\pi_k)_{k \ge 0}$ of stochastic policies is
increasingly greedy with respect to a sequence $(Q_k)_{k \ge 0}$ of Q-functions
$Q_k : S \times A \to \mathbb{R}$ when, for every $k \ge 0$ and every pair $(x, a)$,
$(P^{\pi_{k+1}} Q_{k+1})(x, a) \ge (P^{\pi_k} Q_{k+1})(x, a)$, where
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$
is the product of the matrix $P^\pi$ on state–action pairs (`stateActionKernel`) and the vector
$Q$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Section 3.2, Definition 1 (p. 5), restated as Definition 2 in
Appendix B (p. 10): "We say that a sequence of policies $(\pi_k : k \in \mathbb{N})$ is
increasingly greedy w.r.t. a sequence $(Q_k : k \in \mathbb{N})$ of Q-functions if the following
property holds for all $k$: $P^{\pi_{k+1}} Q_{k+1} \ge P^{\pi_k} Q_{k+1}$." -/
def IsIncreasinglyGreedy (M : MDP S A ℝ) (π : ℕ → StochasticPolicy S A)
    (Q : ℕ → S × A → ℝ) : Prop :=
  ∀ k, stateActionKernel M (π k) *ᵥ Q (k + 1) ≤ stateActionKernel M (π (k + 1)) *ᵥ Q (k + 1)

/-- **Increasingly greedy sequences in Bellman form.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$, real rewards $r(x, a)$ and real transition values
$P(x' \mid x, a)$, and let $\gamma > 0$. A sequence $(\pi_k)_{k \ge 0}$ of stochastic policies is
increasingly greedy with respect to a sequence $(Q_k)_{k \ge 0}$ of Q-functions if and only if
$T^{\pi_{k+1}} Q_{k+1} \ge T^{\pi_k} Q_{k+1}$ at every pair for every $k \ge 0$, where
$T^\pi Q = r + \gamma P^\pi Q$ is the Bellman operator of $\pi$ (`stochQBellman`).

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10), which checks the property for greedy
policies in this form:
"$\mathcal{T}^{\pi_{k+1}} Q_{k+1} = \mathcal{T} Q_{k+1} \ge \mathcal{T}^\pi Q_{k+1}$ for any $\pi$".
The source does not state the equivalence. -/
theorem isIncreasinglyGreedy_iff_stochQBellman_le {M : MDP S A ℝ} {γ : ℝ} (hγ : 0 < γ)
    (π : ℕ → StochasticPolicy S A) (Q : ℕ → S × A → ℝ) :
    IsIncreasinglyGreedy M π Q ↔
      ∀ k, stochQBellman M γ (π k) (Q (k + 1)) ≤ stochQBellman M γ (π (k + 1)) (Q (k + 1)) := by
  refine forall_congr' fun k => forall_congr' fun p => ?_
  simp only [stochQBellman, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_le_add_iff_left,
    mul_le_mul_iff_of_pos_left hγ]

/-- **A statewise condition for an increasingly greedy sequence.** Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$ and nonnegative transition values
$P(x' \mid x, a)$, let $(\pi_k)_{k \ge 0}$ be stochastic policies and $(Q_k)_{k \ge 0}$
Q-functions, and write $(\mathbb{E}_\pi Q)(y) = \sum_{b \in A} \pi(b \mid y)\, Q(y, b)$ for the
average of $Q(y, \cdot)$ under $\pi(\cdot \mid y)$. If
$(\mathbb{E}_{\pi_{k+1}} Q_{k+1})(y) \ge (\mathbb{E}_{\pi_k} Q_{k+1})(y)$ for every $k \ge 0$ and
every state $y$, then $(\pi_k)$ is increasingly greedy with respect to $(Q_k)$.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10), whose proof of Lemma 2 compares, at each
next state $y$, the averages of $Q_{k+1}(y, \cdot)$ under the two policies. The source does not
state the condition. -/
theorem IsIncreasinglyGreedy.of_expect_le {M : MDP S A ℝ} (hP : ∀ x a x', 0 ≤ M.prob x a x')
    {π : ℕ → StochasticPolicy S A} {Q : ℕ → S × A → ℝ}
    (h : ∀ k y, (π k).expect (Q (k + 1)) y ≤ (π (k + 1)).expect (Q (k + 1)) y) :
    IsIncreasinglyGreedy M π Q := by
  intro k p
  rw [(stateActionKernel_mulVec_apply M (π k) (Q (k + 1)) p.1 p.2).2,
    (stateActionKernel_mulVec_apply M (π (k + 1)) (Q (k + 1)) p.1 p.2).2]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h k y) (hP _ _ _)

/-- **Greedy policies form an increasingly greedy sequence.** Let $M$ be a Markov decision process
with finitely many states $S$, a finite nonempty set of actions $A$ and nonnegative transition
values $P(x' \mid x, a)$, let $(Q_k)_{k \ge 0}$ be Q-functions and $(\pi_k)_{k \ge 0}$ stochastic
policies such that, for every $k \ge 1$ and every state $x$, $\pi_k(\cdot \mid x)$ is supported
on the actions maximizing $Q_k(x, \cdot)$. Then $(\pi_k)$ is increasingly greedy with respect to
$(Q_k)$; the policy $\pi_0$ is arbitrary.

In Lean, "supported on the actions maximizing $Q_k(x, \cdot)$" reads:
`Q k (x, a) = qMax (Q k) x` whenever `(π k).prob x a ≠ 0`.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Appendix B (p. 10): "It is obvious to see that this property
holds if all policies $\pi_k$ are greedy w.r.t. $Q_k$."
The source states this for transition probabilities, each $P(\cdot \mid x, a)$ a probability
distribution (Section 1), with every $\pi_k$ greedy; the declaration assumes only nonnegative
transition values and leaves $\pi_0$ arbitrary (derived here). -/
theorem isIncreasinglyGreedy_of_greedy [Nonempty A] {M : MDP S A ℝ}
    (hP : ∀ x a x', 0 ≤ M.prob x a x') {π : ℕ → StochasticPolicy S A} {Q : ℕ → S × A → ℝ}
    (hπ : ∀ k x a, (π (k + 1)).prob x a ≠ 0 → Q (k + 1) (x, a) = qMax (Q (k + 1)) x) :
    IsIncreasinglyGreedy M π Q := by
  -- The source's argument, with `γ = 1`: `T^{π (k+1)} Q (k+1) = T Q (k+1) ≥ T^{π k} Q (k+1)`.
  refine (isIncreasinglyGreedy_iff_stochQBellman_le (M := M) one_pos π Q).2 fun k => ?_
  obtain ⟨hle, heq, -⟩ := qBellman_eq_max_stochQBellman (M := M) hP zero_le_one (Q (k + 1))
  rw [heq (π (k + 1)) (hπ k)]
  exact hle (π k)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
