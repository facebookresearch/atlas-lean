/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.QLambdaCycle

/-!
# Tests for the cycles of Q*(λ)

* `γ = 3/4`, `λ = 1`, `δ = 1/8`: `σ = 1/3`, `κ = 3/4`, and four states satisfy the condition
  (`δ (4/3 - (2/3)(9/16)) = 23/192 ≥ 1/9 = σ²`): the full steps cycle with period `4` at
  distance `3/4` from `Q*`.
* `γ = 9/10`, `λ = 1`: `σ = 1/9` and `σ²/(1 + σ) = 1/90`, so cycles exist for `δ = 1/80`, while
  the convergence condition `γ (1 + λ (δ + √δ)) < 1` holds for `δ = 1/100`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.QLambdaCycle

namespace CSLibExtTest.Algorithms.Lean.MDP.QLambdaCycle

/-- With `γ = 3/4`, `λ = 1` and `δ = 1/8`, four states give a cycle of period `4` at distance
`3/4` from the optimal action value. -/
example : ∃ (M : MDP (ZMod 4) (Fin 3) ℝ) (hM : M.Stochastic) (μ : ℕ → ZMod 4 → Fin 3 → ℝ)
    (Q₀ : ZMod 4 × Fin 3 → ℝ), (∀ k y b, 0 ≤ μ k y b) ∧ (∀ k y, ∑ b, μ k y b = 1) ∧
    ∀ Q D : ℕ → ZMod 4 × Fin 3 → ℝ, Q 0 = Q₀ →
      (∀ k p, D k p = qBellman M (3 / 4) (Q k) p - Q k p +
        1 * (3 / 4) * ∑ y, M.prob p.1 p.2 y * ∑ b, μ k y b * D k (y, b)) →
      (∀ k p, Q (k + 1) p = Q k p + D k p) →
      (∀ k y, 1 - 1 / 8 ≤ ∑ b ∈ univ.filter (fun b => Q k (y, b) = qMax (Q k) y), μ k y b) ∧
      (∀ k, Q (k + 4) = Q k) ∧
      ∀ k, dist (Q k) (optimalQ M (3 / 4) hM (by norm_num) (by norm_num)) = 3 / 4 := by
  obtain ⟨M, hM, μ, Q₀, -, -, hμ0, hμ1, -, h⟩ :=
    (qLambda_cycle (γ := 3 / 4) (lam := 1) (δ := 1 / 8) (σ := 1 / 3) (κ := 3 / 4) (by norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 4 (by norm_num) (by norm_num)
  exact ⟨M, hM, μ, Q₀, hμ0, hμ1, h⟩

/-- With `γ = 9/10` and `λ = 1`, the convergence condition holds for `δ = 1/100`, and cycles
exist for `δ = 1/80`. -/
example : (9 / 10 : ℝ) * (1 + 1 * (1 / 100 + √(1 / 100))) < 1 ∧
    ∃ n, 2 ≤ n ∧ (1 / 9 : ℝ) ^ 2 ≤ 1 / 80 * (1 + 1 / 9 - (1 - 1 / 9) * (9 / 10) ^ (n - 2)) := by
  refine ⟨?_, (qLambda_cycle (γ := 9 / 10) (lam := 1) (δ := 1 / 80) (σ := 1 / 9)
    (κ := 9 / 10) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num)⟩
  rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.QLambdaCycle
