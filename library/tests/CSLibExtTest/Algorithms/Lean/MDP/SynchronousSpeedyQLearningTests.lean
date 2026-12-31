/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SynchronousSpeedyQLearning

/-!
# Tests for synchronous speedy Q-learning

* The first step: since $\alpha_0 = 1$, $Q_1 = \mathcal{T}_0 Q_0$.
* With $\gamma = 1/2$, rewards bounded by $1$ and $|Q_0| \le 2$, the increments of the noise are
  at most $2$ in absolute value.
* Next states drawn from a generative model give independent next-state maps, and two different
  draws take given values with the product of the two transition probabilities.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SynchronousSpeedyQLearning

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision

/-- The first step: since $\alpha_0 = 1$, the first iterate is the empirical Bellman optimality
operator of the first draws applied to the initial action-value function. The example assumes
nothing. -/
example {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ)
    (y : ℕ → S × A → S) (Q0 : S × A → ℝ) :
    speedyQ M γ y Q0 1 = empiricalQBellman M γ (y 0) Q0 := by
  rw [speedyQ_succ]
  funext p
  simp [speedyQ, speedyQPair]

/-- With $\gamma = 1/2$, rewards bounded by $1$ and $|Q_0| \le 2$, every increment of the noise has
absolute value at most $2$. The example assumes stochastic transitions, the bound on the rewards
and the bound on $Q_0$. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (hr : ∀ s a, |M.reward s a| ≤ 1) (y : ℕ → S × A → S)
    {Q0 : S × A → ℝ} (hQ0 : ∀ p, |Q0 p| ≤ 2) (p : S × A) (i : ℕ) :
    |speedyIncrement M (1 / 2) y Q0 p i| ≤ 2 := by
  have h := abs_speedyIncrement_le hM (γ := 1 / 2) (by norm_num) (V := 2) hr (by norm_num) y hQ0 p i
  norm_num at h ⊢
  linarith

/-- Next states drawn from a generative model give independent next-state maps for the different
steps. The example assumes measurable singletons of the states and draws from a generative model on
a probability space. -/
example {S A Ω : Type} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {M : MDP S A ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : ℕ → S × A → Ω → S} (hy : IsGenerativeDraws M μ y) : iIndepFun (fun k ω p ↦ y k p ω) μ :=
  hy.measurable_iIndepFun.2.1

/-- Two different draws, for the pairs $p$ at step $j$ and $p'$ at step $k$, take the values $s$ and
$s'$ together with probability $P(s \mid p) \, P(s' \mid p')$, so one random draw cannot serve two
calls of the generative model. The example assumes measurable singletons of the states and draws
from a generative model on a probability space. -/
example {S A Ω : Type} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {M : MDP S A ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : ℕ → S × A → Ω → S} (hy : IsGenerativeDraws M μ y) {j k : ℕ} {p p' : S × A}
    (hne : (j, p) ≠ (k, p')) (s s' : S) :
    μ.real (y j p ⁻¹' {s} ∩ y k p' ⁻¹' {s'}) = M.prob p.1 p.2 s * M.prob p'.1 p'.2 s' := by
  rw [measureReal_def, (hy.indep.indepFun hne).measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton s) (measurableSet_singleton s'), ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (hy.law j p s) (hy.law k p' s')

end CSLibExtTest.Algorithms.Lean.MDP.SynchronousSpeedyQLearning
