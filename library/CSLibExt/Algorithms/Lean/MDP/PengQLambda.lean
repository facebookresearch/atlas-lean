/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint

/-!
# Peng's Q(λ) evaluation operator and its fixed point

Let `M` be a finite stochastic Markov decision process, `0 ≤ γ < 1` a discount, `0 ≤ λ ≤ 1` and
`μ`, `π` two stochastic policies, a behaviour policy and a target policy. On Q-functions
`Q : S × A → ℝ`, the operator `R_λ` defined here sends `Q` to the unique solution `X` of

`X = r + (1 - λ) γ P^π Q + λ γ P^μ X`,

where `P^ν((x, a), (y, b)) = P(y | x, a) ν(b | y)` is the state-action transition matrix of a
policy `ν`: the value of the Markov reward process on state-action pairs with transition matrix
`P^μ`, discount `λ γ` and reward `r + (1 - λ) γ P^π Q`. We call it Peng's Q(λ) evaluation
operator, after Peng and Williams.

Its fixed points are exactly the action value `Q^ν` of the mixture policy
`ν = λ μ + (1 - λ) π`: a fixed point solves `Q = r + γ ((1 - λ) P^π + λ P^μ) Q = T^ν Q`, since the
state-action matrix is affine in the policy, and `Q^ν` is the only fixed point of the Bellman
operator `T^ν`. When `λ = 0` or `μ = π` the mixture has the action value of `π`.

## Main definitions

* `pengQLambda`: the operator `R_λ`.

## Main statements

* `pengQLambda_spec`: the defining equation and its uniqueness, the fixed points, and the cases
  `λ = 0` and `μ = π`.

## References

* J. Peng and R. J. Williams, *Incremental Multi-Step Q-Learning*, Machine Learning, 1996 (not
  read; unverified).
* T. Kozuno, Y. Tang, M. Rowland, R. Munos, S. Kapturowski, W. Dabney, M. Valko and D. Abel,
  *Revisiting Peng's Q(λ) for Modern Reinforcement Learning*, ICML 2021 (not read; unverified).
* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
  arXiv:1606.02647v2, Section 1, equation (1) and the sentence after it, and Section 3.1,
  Theorem 1, for the action value as the unique fixed point of the Bellman operator (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

/-- **Peng's Q(λ) evaluation operator.** Let $M$ be a Markov decision process with finite state
and action sets $S$ and $A$, real rewards $r(x, a)$ and nonnegative transition probabilities
$P(y \mid x, a)$ summing to one over $y$, let $0 \le \gamma < 1$ be a discount and
$0 \le \lambda \le 1$, and let $\mu$ (the behaviour policy) and $\pi$ (the target policy) be
stochastic policies. For a stochastic policy $\nu$, let $P^\nu$ be the matrix on state–action
pairs with entries $P^\nu((x, a), (y, b)) = P(y \mid x, a)\, \nu(b \mid y)$. The operator sends a
function $Q : S \times A \to \mathbb{R}$ to the value $\mathcal{R}_\lambda Q$ of the Markov reward
process on state–action pairs with transition matrix $P^\mu$, discount $\lambda\gamma$ and reward
$r + (1 - \lambda)\gamma P^\pi Q$, that is, to the unique function $X$ with

$$X = r + (1 - \lambda)\gamma P^\pi Q + \lambda\gamma P^\mu X.$$

We call it Peng's Q(λ) evaluation operator, after Peng and Williams.

Source: derived here. Background: J. Peng and R. J. Williams, *Incremental Multi-Step
Q-Learning*, Machine Learning, 1996 (not read; unverified). -/
noncomputable def pengQLambda (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (μ π : StochasticPolicy S A) (Q : S × A → ℝ) :
    S × A → ℝ :=
  mrpValue (stateActionKernel M μ) (stateActionKernel_mem hM μ) (mul_nonneg hl0 hγ0)
    ((mul_le_of_le_one_left hγ0 hl1).trans_lt hγ1)
    (Function.uncurry M.reward + ((1 - lam) * γ) • (stateActionKernel M π *ᵥ Q))

-- The state-action matrix is affine in the policy:
-- `P^((1 - λ) π + λ μ) Q = (1 - λ) P^π Q + λ P^μ Q`.
omit [DecidableEq S] [DecidableEq A] in
private theorem stateActionKernel_mix_mulVec (M : MDP S A ℝ) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (π μ : StochasticPolicy S A) (Q : S × A → ℝ) :
    stateActionKernel M (StochasticPolicy.mix lam hl0 hl1 π μ) *ᵥ Q =
      (1 - lam) • (stateActionKernel M π *ᵥ Q) + lam • (stateActionKernel M μ *ᵥ Q) := by
  funext p
  simp only [mulVec, dotProduct, stateActionKernel, StochasticPolicy.mix_prob, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

-- The Bellman operator of the mixture policy, split along the two policies.
omit [DecidableEq S] [DecidableEq A] in
private theorem stochQBellman_mix (M : MDP S A ℝ) (γ : ℝ) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (π μ : StochasticPolicy S A) (Q : S × A → ℝ) :
    stochQBellman M γ (StochasticPolicy.mix lam hl0 hl1 π μ) Q =
      Function.uncurry M.reward + ((1 - lam) * γ) • (stateActionKernel M π *ᵥ Q) +
        (lam * γ) • (stateActionKernel M μ *ᵥ Q) := by
  rw [stochQBellman, stateActionKernel_mix_mulVec]
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The fixed point of Peng's Q(λ) operator is the action value of the mixture policy.** Let
$M$ be a Markov decision process with finite state and action sets $S$ and $A$, real rewards
$r(x, a)$ and nonnegative transition probabilities $P(y \mid x, a)$ summing to one over $y$, let
$0 \le \gamma < 1$ be a discount and $0 \le \lambda \le 1$, and let $\mu$ and $\pi$ be stochastic
policies. For a stochastic policy $\nu$, let $P^\nu$ be the matrix on state–action pairs with
entries $P^\nu((x, a), (y, b)) = P(y \mid x, a)\, \nu(b \mid y)$, let $V^\nu$ be the state value
of $\nu$ and $Q^\nu(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a)\, V^\nu(y)$ its action value.
For $Q : S \times A \to \mathbb{R}$, let $\mathcal{R}_\lambda Q$ be the value of the Markov reward
process on state–action pairs with transition matrix $P^\mu$, discount $\lambda\gamma$ and reward
$r + (1 - \lambda)\gamma P^\pi Q$. Let $\nu = \lambda\mu + (1 - \lambda)\pi$ be the mixture policy,
$\nu(a \mid x) = \lambda\mu(a \mid x) + (1 - \lambda)\pi(a \mid x)$. Then:

1. for all $Q$ and $X$, $X = \mathcal{R}_\lambda Q$ if and only if
   $X = r + (1 - \lambda)\gamma P^\pi Q + \lambda\gamma P^\mu X$;
2. for every $Q$, $\mathcal{R}_\lambda Q = Q$ if and only if $Q = Q^\nu$;
3. if $\lambda = 0$ or $\mu = \pi$, then $Q^\nu = Q^\pi$.

Source: derived here, except that the action value of a policy is the unique fixed point of its
Bellman operator $T^\nu Q = r + \gamma P^\nu Q$, which statement 2 uses for the mixture policy:
R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
arXiv:1606.02647v2, Section 1, equation (1) and the sentence after it, and Section 3.1,
Theorem 1, for uniqueness (not read; unverified). Background: J. Peng and R. J. Williams,
*Incremental Multi-Step Q-Learning*, Machine Learning, 1996 (not read; unverified); T. Kozuno,
Y. Tang, M. Rowland, R. Munos, S. Kapturowski, W. Dabney, M. Valko and D. Abel, *Revisiting Peng's
Q(λ) for Modern Reinforcement Learning*, ICML 2021 (not read; unverified). -/
theorem pengQLambda_spec (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (μ π : StochasticPolicy S A) :
    (∀ Q X : S × A → ℝ, X = pengQLambda hM hγ0 hγ1 hl0 hl1 μ π Q ↔
        X = Function.uncurry M.reward + ((1 - lam) * γ) • (stateActionKernel M π *ᵥ Q) +
          (lam * γ) • (stateActionKernel M μ *ᵥ X)) ∧
      (∀ Q : S × A → ℝ, pengQLambda hM hγ0 hγ1 hl0 hl1 μ π Q = Q ↔
        Q = Function.uncurry (stochQValue hM hγ0 hγ1 (StochasticPolicy.mix lam hl0 hl1 π μ))) ∧
      (lam = 0 ∨ μ = π →
        stochQValue hM hγ0 hγ1 (StochasticPolicy.mix lam hl0 hl1 π μ) =
          stochQValue hM hγ0 hγ1 π) := by
  set ν := StochasticPolicy.mix lam hl0 hl1 π μ with hν
  have hchar : ∀ Q X : S × A → ℝ, X = pengQLambda hM hγ0 hγ1 hl0 hl1 μ π Q ↔
      X = Function.uncurry M.reward + ((1 - lam) * γ) • (stateActionKernel M π *ᵥ Q) +
        (lam * γ) • (stateActionKernel M μ *ᵥ X) := by
    intro Q X
    constructor
    · rintro rfl
      funext p
      rw [pengQLambda, mrpValue_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    · intro h
      refine eq_mrpValue _ _ _ fun p => ?_
      conv_lhs => rw [h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have hfix := stochQValue_unique_fixedPoint hM hγ0 hγ1 ν
  refine ⟨hchar, fun Q => ?_, fun h => ?_⟩
  · rw [eq_comm, hchar Q Q, ← stochQBellman_mix M γ hl0 hl1 π μ Q, eq_comm]
    exact ⟨hfix.2.1 Q, fun h => h ▸ hfix.1⟩
  · -- In both cases the Bellman operators of `ν` and `π` agree.
    have hT : ∀ Q, stochQBellman M γ ν Q = stochQBellman M γ π Q := by
      intro Q
      rw [stochQBellman_mix, stochQBellman]
      funext p
      rcases h with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hu := (stochQValue_unique_fixedPoint hM hγ0 hγ1 π).2.1 _
      ((hT _).symm.trans hfix.1)
    funext x a
    exact congrFun hu (x, a)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
