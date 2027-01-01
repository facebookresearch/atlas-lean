/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman

/-!
# Single-sample bias and double sampling for Bellman residuals

Let a finite stochastic Markov decision process, a stochastic policy, a Q-function and a
state–action pair be fixed. Write the policy average of the Q-function at a next state as $V(y)$.
The expected square of the sampled Bellman residual is the square of the true Bellman residual
plus the transition variance of $V$, multiplied by the squared discount. It is therefore generally
biased upward as an estimator of the squared Bellman residual.

Using two independent next states removes that variance term: the expected product of their sampled
residuals is exactly the squared Bellman residual. The theorem below states both facts as finite
sums, with the double sum carrying the product law of the two independent next states.

## References

* A. Antos, Cs. Szepesvári and R. Munos, *Learning Near-Optimal Policies with Bellman-Residual
  Minimization Based Fitted Policy Iteration and a Single Sample Path*, Machine Learning, 2008
  (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-- **Single-sample bias and double-sample identity for the squared Bellman residual.** Let $M$ be a
Markov decision process with finite state and action sets, deterministic real reward $r(x,a)$ and
stochastic transition probabilities $P(y\mid x,a)$. Let $\pi$ be a stochastic policy, let $Q$ be a
real-valued Q-function and let $\gamma$ be real. Fix a state–action pair $(x,a)$ and write

$$V(y)=\sum_b \pi(b\mid y)Q(y,b).$$

For a next state $Y$ with law $P(\cdot\mid x,a)$, set
$\delta(Y)=r(x,a)+\gamma V(Y)-Q(x,a)$. Then:

1. the expected squared single-sample residual is

   $$\mathbb{E}[\delta(Y)^2]
     =((T^\pi Q)(x,a)-Q(x,a))^2+\gamma^2\operatorname{Var}(V(Y)),$$

   where
   $\operatorname{Var}(V(Y))=\sum_y P(y\mid x,a)
   (V(y)-\sum_z P(z\mid x,a)V(z))^2$;
2. if $Y'$ is an independent next state with the same law, the double-sample product is unbiased:

   $$\mathbb{E}[\delta(Y)\delta(Y')]=((T^\pi Q)(x,a)-Q(x,a))^2.$$

The expectations are the finite sums in the conclusion, and $T^\pi$ is the Q-function Bellman
operator of the policy.

Source: derived here. Background: A. Antos, Cs. Szepesvári and R. Munos, *Learning Near-Optimal
Policies with Bellman-Residual Minimization Based Fitted Policy Iteration and a Single Sample Path*,
Machine Learning, 2008 (not read; unverified). -/
theorem bellmanResidual_single_double_sampling (hM : M.Stochastic) (π : StochasticPolicy S A)
    (Q : S × A → ℝ) (x : S) (a : A) :
    (∑ y, M.prob x a y *
        (M.reward x a + γ * π.expect Q y - Q (x, a)) ^ 2) =
        (stochQBellman M γ π Q (x, a) - Q (x, a)) ^ 2 +
          γ ^ 2 * ∑ y, M.prob x a y *
            (π.expect Q y - ∑ z, M.prob x a z * π.expect Q z) ^ 2 ∧
      (∑ y, ∑ y', M.prob x a y * M.prob x a y' *
        ((M.reward x a + γ * π.expect Q y - Q (x, a)) *
          (M.reward x a + γ * π.expect Q y' - Q (x, a)))) =
        (stochQBellman M γ π Q (x, a) - Q (x, a)) ^ 2 := by
  classical
  let V : S → ℝ := π.expect Q
  let c : ℝ := M.reward x a - Q (x, a)
  let m : ℝ := ∑ y, M.prob x a y * V y
  have hp : ∑ y, M.prob x a y = 1 := hM.2 x a
  have hδ (y : S) : M.reward x a + γ * π.expect Q y - Q (x, a) = c + γ * V y := by
    simp only [c, V]
    ring
  have hbell : stochQBellman M γ π Q (x, a) - Q (x, a) = c + γ * m := by
    rw [stochQBellman_apply, qValue]
    simp only [c, m, V]
    ring
  have hvar : ∑ y, M.prob x a y * (V y - m) ^ 2 =
      ∑ y, M.prob x a y * V y ^ 2 - m ^ 2 := by
    calc
      _ = ∑ y, (M.prob x a y * V y ^ 2 -
          (2 * m) * (M.prob x a y * V y) + m ^ 2 * M.prob x a y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hp]
        dsimp only [m]
        ring
  have hsecond : ∑ y, M.prob x a y * (c + γ * V y) ^ 2 =
      c ^ 2 + 2 * c * γ * m + γ ^ 2 * ∑ y, M.prob x a y * V y ^ 2 := by
    calc
      _ = ∑ y, (c ^ 2 * M.prob x a y +
          (2 * c * γ) * (M.prob x a y * V y) +
          γ ^ 2 * (M.prob x a y * V y ^ 2)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, hp]
        simp only [mul_one]
        dsimp only [m]
  have hmean : ∑ y, M.prob x a y * (c + γ * V y) = c + γ * m := by
    calc
      _ = ∑ y, (c * M.prob x a y + γ * (M.prob x a y * V y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]
        simp only [mul_one]
        dsimp only [m]
  constructor
  · simp_rw [hδ]
    rw [hbell]
    change (∑ y, M.prob x a y * (c + γ * V y) ^ 2) =
      (c + γ * m) ^ 2 + γ ^ 2 * ∑ y, M.prob x a y * (V y - m) ^ 2
    rw [hsecond, hvar]
    ring
  · simp_rw [hδ]
    rw [hbell]
    change (∑ y, ∑ y', M.prob x a y * M.prob x a y' *
      ((c + γ * V y) * (c + γ * V y'))) = (c + γ * m) ^ 2
    calc
      _ = ∑ y, ∑ y', (M.prob x a y * (c + γ * V y)) *
          (M.prob x a y' * (c + γ * V y')) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
      _ = (∑ y, M.prob x a y * (c + γ * V y)) *
          (∑ y', M.prob x a y' * (c + γ * V y')) := by
            rw [Finset.sum_mul_sum]
      _ = _ := by rw [hmean]; ring

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
