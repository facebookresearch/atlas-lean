/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BoltzmannValueIteration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for value iteration with the Boltzmann backup

* The threshold $1/c$ lies between $5/6$ and $100/119$.
* At $\beta = 0$ the backup of two values is their mean.
* For $\beta \ne 0$ the backup of two values is not $1$-Lipschitz for the maximum distance, from
  the least constant $c > 1$.
* With one action, value iteration with the Boltzmann backup is the Bellman optimality operator.
* Stay or move with two actions: at $\gamma = 1/2$ exactly one fixed point, for every $\beta$ and
  every reward $r$; at $\gamma = 9/10$, $\beta = 1$ and $r = 2c$, three fixed points.
* Stay or move with $101$ actions, $\gamma = 1/2$, $\beta = 1$ and $r = \log 100$: three fixed
  points.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BoltzmannValueIteration

open Cslib.Algorithms.Lean.MarkovDecision

/-- The threshold $1/c$ lies between $5/6$ and $100/119$. -/
theorem inv_boltzmannConstant_mem :
    5 / 6 < boltzmannConstant⁻¹ ∧ boltzmannConstant⁻¹ < 100 / 119 := by
  obtain ⟨-, -, h1, h2⟩ := boltzmannConstant_spec
  have hc : 0 < boltzmannConstant := by linarith
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hc]
    linarith
  · rw [inv_lt_comm₀ hc (by norm_num)]
    linarith

/-- At inverse temperature $0$ the backup of two values is their mean. -/
theorem boltzmannOperator_zero (x : Fin 2 → ℝ) :
    boltzmannOperator 0 x = (x 0 + x 1) / 2 := by
  simp [boltzmannOperator, Real.softmax, Fin.sum_univ_two]
  ring

/-- For every inverse temperature $\beta \ne 0$ the backup of two values is not $1$-Lipschitz for
the maximum distance. -/
theorem not_lipschitzWith_one {β : ℝ} (hβ : β ≠ 0) :
    ¬ LipschitzWith 1 (boltzmannOperator (ι := Fin 2) β) := by
  intro h
  have hle := (isLeast_lipschitzWith_boltzmannOperator (Fintype.card_fin 2) hβ).2 h
  obtain ⟨-, -, h1, -⟩ := boltzmannConstant_spec
  have : boltzmannConstant ≤ 1 := by
    have := Real.toNNReal_le_iff_le_coe.1 hle
    simpa using this
  linarith

/-- With one action, value iteration with the Boltzmann backup is the Bellman optimality
operator. -/
theorem boltzmannBellman_one_action {S : Type*} [Fintype S] (M : MDP S (Fin 1) ℝ) (β γ : ℝ) :
    boltzmannBellman M β γ = bellman M γ := by
  funext V s
  simp [boltzmannBellman, bellman, boltzmannOperator, Real.softmax]

-- Stay or move is stochastic.
private theorem stayOrMove_stochastic (n : ℕ) (r : ℝ) : (stayOrMove n r).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [stayOrMove]
    split_ifs <;> norm_num
  · by_cases ha : a = 0 <;> fin_cases s <;> simp [stayOrMove, Fin.sum_univ_two, ha]

/-- Stay or move with two actions at $\gamma = 1/2$: exactly one fixed point, for every inverse
temperature $\beta$ and every reward $r$. -/
theorem existsUnique_half (β r : ℝ) :
    ∃! V : Fin 2 → ℝ, boltzmannBellman (stayOrMove 1 r) β (1 / 2) V = V := by
  obtain ⟨-, -, -, h2⟩ := boltzmannConstant_spec
  exact (boltzmannBellman_contracting (stayOrMove_stochastic 1 r) (by simp) β (by norm_num)
    (by linarith)).2

/-- Stay or move with two actions at $\gamma = 9/10$, $\beta = 1$ and reward $2c$: three fixed
points. -/
theorem three_fixedPoints_nine_tenths :
    ∃ V₁ V₂ V₃ : Fin 2 → ℝ, V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / 1)) 1 (9 / 10) V₁ = V₁ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / 1)) 1 (9 / 10) V₂ = V₂ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / 1)) 1 (9 / 10) V₃ = V₃ := by
  obtain ⟨-, -, h1, -⟩ := boltzmannConstant_spec
  exact exists_three_fixedPoints_two one_ne_zero (by linarith) (by norm_num)

/-- Stay or move with $101$ actions at $\gamma = 1/2$, $\beta = 1$ and reward $\log 100$: three
fixed points. -/
theorem three_fixedPoints_hundred :
    ∃ V₁ V₂ V₃ : Fin 2 → ℝ, V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      boltzmannBellman (stayOrMove 100 (Real.log 100 / 1)) 1 (1 / 2) V₁ = V₁ ∧
      boltzmannBellman (stayOrMove 100 (Real.log 100 / 1)) 1 (1 / 2) V₂ = V₂ ∧
      boltzmannBellman (stayOrMove 100 (Real.log 100 / 1)) 1 (1 / 2) V₃ = V₃ := by
  have h := exists_three_fixedPoints_of_lt_log (n := 100) (β := 1) (γ := 1 / 2) one_ne_zero
    (by norm_num) (by norm_num) ?_
  · exact_mod_cast h
  · rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [this]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := pow_lt_pow_left₀ he h0.le (by norm_num)
      _ < ((100 : ℕ) : ℝ) := by norm_num

end CSLibExtTest.Algorithms.Lean.MDP.BoltzmannValueIteration
