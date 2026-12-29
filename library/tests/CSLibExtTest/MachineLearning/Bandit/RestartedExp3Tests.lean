/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.RestartedExp3
import Mathlib.Tactic

/-!
# Tests for restarting Exp3

* `variation_const` and `dynamic_regret_const`: rewards that do not change have variation `0`, so
  the dynamic regret of the restarted strategy is at most `(n / H + 1) · 2 √(H k log k)`.
* `dynamic_regret_const_choice`: for the bound `V = 0` on the variation, the chosen block length
  gives a dynamic regret of at most `4 √(n k log k)` on every table with constant rewards.
* `variation_swap` and `dynamic_regret_swap`: two arms that exchange their rewards once, in the
  middle of four rounds, have variation `1`, so the dynamic regret is at most
  `2 H + (4 / H + 1) · 2 √(2 H log 2)`.
-/

open Finset Cslib.MachineLearning.Bandit.Adversarial

namespace CSLibExtTest.MachineLearning.Bandit.RestartedExp3

-- Rewards that do not change have variation `0`.
theorem variation_const {k n : ℕ} [NeZero k] (c : Fin k → ℝ) :
    variation (fun _ : Fin n => c) = 0 := by
  simp [variation]

-- With rewards that do not change, only the regret of Exp3 in the blocks remains.
theorem dynamic_regret_const {k n H : ℕ} [NeZero k] (hH : 1 ≤ H) (c : Fin k → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ _t : Fin n, univ.sup' univ_nonempty c -
        (actionLaw (restartedExp3 H) (fun _ : Fin n => c)).expect (fun a => ∑ t, c (a t)) ≤
      (n / H + 1) * (2 * √(H * k * Real.log k)) := by
  have h := restartedExp3_dynamic_regret.1 H hH (fun _ : Fin n => c) fun _ i => hc i
  rw [variation_const, mul_zero, zero_add] at h
  exact h

-- For the bound `0` on the variation, the chosen block length gives `4 √(n k log k)`.
theorem dynamic_regret_const_choice {k : ℕ} [NeZero k] (n : ℕ) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ c : Fin k → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      ∑ _t : Fin n, univ.sup' univ_nonempty c -
          (actionLaw (restartedExp3 H) (fun _ : Fin n => c)).expect (fun a => ∑ t, c (a t)) ≤
        4 * √(n * k * Real.log k) := by
  obtain ⟨H, hH, h⟩ := (restartedExp3_dynamic_regret (k := k)).2 n 0 le_rfl
  refine ⟨H, hH, fun c hc => ?_⟩
  have h' := h (fun _ : Fin n => c) (fun _ i => hc i) (by rw [variation_const])
  rw [mul_zero, zero_mul, Real.zero_rpow (by norm_num), mul_zero, zero_add] at h'
  exact h'

-- Two arms exchange their rewards after two of four rounds.
noncomputable def swap : Fin 4 → Fin 2 → ℝ := fun t => if (t : ℕ) < 2 then ![1, 0] else ![0, 1]

-- The largest of two numbers.
theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine sup'_le _ _ fun i _ => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

theorem variation_swap : variation swap = 1 := by
  simp only [variation, Fin.sum_univ_four, sup'_fin_two]
  norm_num [swap]

-- On this table the dynamic regret of the restarted strategy is at most
-- `2 H + (4 / H + 1) · 2 √(2 H log 2)`.
theorem dynamic_regret_swap {H : ℕ} (hH : 1 ≤ H) :
    ∑ t, univ.sup' univ_nonempty (fun i => swap t i) -
        (actionLaw (restartedExp3 H) swap).expect (fun a => ∑ t, swap t (a t)) ≤
      2 * H + (4 / H + 1) * (2 * √(H * 2 * Real.log 2)) := by
  have hx : ∀ t i, swap t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro t i
    fin_cases t <;> fin_cases i <;> norm_num [swap]
  have h := (restartedExp3_dynamic_regret (k := 2)).1 H hH swap hx
  rw [variation_swap, mul_one] at h
  simpa using h

end CSLibExtTest.MachineLearning.Bandit.RestartedExp3
