/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.WeightedEvaluationOperator

/-!
# Tests for evaluation updates with weights on the temporal differences

* `N = I`: the update is the Bellman operator of `π`; its error matrix is `γ P^π`, without negative
  entries, every rate equals `γ`, and it is a `γ`-contraction.
* `N = G = (I - γ P^π)⁻¹`: one update gives `Q^π`.
* `N = 0`: its error matrix is `I` and every rate equals `1`.
-/

open Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (π : StochasticPolicy S A)

/-! ### The Bellman operator -/

-- With `N = I` the update is the Bellman operator.
example (Q : S × A → ℝ) : weightedEvaluation M γ π 1 Q = stochQBellman M γ π Q := by
  simp [weightedEvaluation]

include hM hγ0 hγ1 in
-- With `N = I` every rate is `γ`, and the update is a `γ`-contraction.
example :
    (∀ p, ∑ q, |errorMatrix M γ π 1 p q| = γ) ∧
    ∀ Q Q', ‖weightedEvaluation M γ π 1 Q - weightedEvaluation M γ π 1 Q'‖ ≤ γ * ‖Q - Q'‖ := by
  have hE : errorMatrix M γ π 1 = γ • stateActionKernel M π := by
    simp [errorMatrix]
  have hE0 : ∀ p q, 0 ≤ errorMatrix M γ π 1 p q := fun p q ↦ by
    rw [hE]
    exact mul_nonneg hγ0 (nonneg_of_mem_rowStochastic (stateActionKernel_mem hM π))
  have h1 : ∀ p : S × A, ∑ q, (1 : Matrix (S × A) (S × A) ℝ) p q = 1 := fun p ↦ by
    simp [Matrix.one_apply]
  obtain ⟨-, -, -, h4⟩ := weightedEvaluation_rate hM hγ0 hγ1 π 1
  obtain ⟨hsum, -, -, hcon⟩ := h4 hE0
  refine ⟨fun p ↦ ?_, hcon fun p ↦ (h1 p).ge⟩
  rw [hsum p, h1 p]
  ring

/-! ### The discounted visits -/

include hM hγ0 hγ1 in
-- With `N = G` one update gives `Q^π`, whatever `Q`.
example (Q : S × A → ℝ) :
    weightedEvaluation M γ π (1 - γ • stateActionKernel M π)⁻¹ Q =
      Function.uncurry (stochQValue hM hγ0 hγ1 π) :=
  (weightedEvaluation_sub_stochQValue hM hγ0 hγ1 π _).2.2.2.2.2 rfl Q

/-! ### No update -/

-- With `N = 0` the error matrix is `I` and every rate is `1`.
example (p : S × A) : ∑ q, |errorMatrix M γ π 0 p q| = 1 := by
  simp only [errorMatrix, zero_mul, sub_zero, Matrix.one_apply]
  simp [apply_ite]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
