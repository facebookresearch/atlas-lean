/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.StochasticLogisticInvasion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Population thresholds on either side of a computable barrier -/

open StochasticLogistic Filter Topology Real

noncomputable section
namespace StochasticLogisticTest

-- The log ratio is x - 1, so the potential is x²/2 - x and the barrier is 2.
private def model : Rates where
  birth _ := 1
  death x := exp (x - 1)
  birth_cont := continuousOn_const
  death_cont := by fun_prop
  birth_anti := fun _ _ _ _ _ => le_rfl
  death_mono := fun _ _ _ _ h => exp_monotone (sub_le_sub_right h _)
  birth_pos := fun _ _ => one_pos
  death_zero := (exp_pos _).le
  death_pos := fun _ _ => exp_pos _

private theorem barrier : model.V 2 = 0 := by
  simp only [Rates.V, model, div_one, log_exp]
  rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (continuous_id.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
  norm_num

-- At scale 2 and state 2 the two jump rates are both 2, unless the chain has stopped.
example : model.generator 2 4 2 3 = 2 ∧ model.generator 2 4 2 1 = 2 ∧
    model.generator 2 4 2 2 = -4 ∧ model.generator 2 4 4 3 = 0 := by
  norm_num [Rates.generator, model]

example : model.extinctionFirst 3 4 5 = 0 ∧ model.reachFirst 3 4 4 = 1 := by
  simp [Rates.extinctionFirst, Rates.reachFirst]

-- The same starting size n is below both targets. It reaches density 3/2 with high
-- probability but is unlikely to reach density 3. A fixed start has a different limit.
example :
    Tendsto (fun n : ℕ => model.extinctionFirst n ⌊(3 / 2 : ℝ) * n⌋₊ 2) atTop
      (𝓝 (exp (-1) ^ 2)) ∧
    Tendsto (fun n : ℕ => model.reachFirst n ⌊(3 / 2 : ℝ) * n⌋₊ n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => model.extinctionFirst n ⌊(3 : ℝ) * n⌋₊ n) atTop (𝓝 1) := by
  have h := model.invasion_and_barrier (κ := 1) one_pos
    (fun _ _ hx => exp_lt_one_iff.mpr (sub_neg.mpr hx)) (by simp [model])
    (fun _ hx => one_lt_exp_iff.mpr (sub_pos.mpr hx)) (fun h => ((exp_pos _).ne' h).elim)
  obtain ⟨ha, hb, hc⟩ := h.2.2.2.2 2 (by norm_num) barrier
  refine ⟨?_, (hb (3 / 2) (by norm_num) (by norm_num) id tendsto_id).2,
    (hc 3 (by norm_num) id 2 (by norm_num) ?_).1⟩
  · simpa only [model, zero_sub, div_one] using
      (ha (3 / 2) (by norm_num) (by norm_num) 2 (by decide)).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ) < 2 * n
    linarith [show (0 : ℝ) < n by exact_mod_cast hn]

-- Separation from the target 4 does not bound the initial density by 2 + 1/2.
example (n : ℕ) (hn : 0 < n) :
    (↑(3 * n) : ℝ) < 7 / 2 * n ∧ (7 / 2 : ℝ) < 4 ∧ model.everAbove n (2 + 1 / 2) (3 * n) = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ⌊(2 + 1 / 2 : ℝ) * n⌋₊ < 3 * n := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith
  refine ⟨by push_cast; linarith, by norm_num, ?_⟩
  rw [model.everAbove_eq_reachFirst hn (by norm_num), Rates.reachFirst,
    dite_eq_right (fun h => (not_lt.mpr (Nat.succ_le_of_lt hm)) h.2)]

-- Equality at the density bound does not count as a strict exceedance.
example : model.everAbove 2 (5 / 2) 5 = model.reachFirst 2 6 5 := by
  rw [model.everAbove_eq_reachFirst (by decide) (by norm_num)]
  norm_num

-- The bound holds even when the initial density equals the barrier at every scale.
example (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => model.everAbove n (2 + ε) (2 * n)) atTop (𝓝 0) := by
  have h := model.tendsto_everAbove_iff (κ := 1) one_pos
    (fun _ _ hx => exp_lt_one_iff.mpr (sub_neg.mpr hx)) (by simp [model])
    (fun _ hx => one_lt_exp_iff.mpr (sub_pos.mpr hx)) (fun h => ((exp_pos _).ne' h).elim)
    (by norm_num) barrier (fun n => 2 * n)
  refine h.mpr ?_ ε hε
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [mul_div_cancel_right₀ _ hn'.ne']
  exact le_add_of_nonneg_right hδ.le

-- The limiting per-capita death rate may be zero. Here the integrable logarithmic
-- singularity gives V(x) = x log x - x, and the barrier is exp(1).
private def singular : Rates where
  birth _ := 1
  death x := x
  birth_cont := continuousOn_const
  death_cont := continuousOn_id
  birth_anti := fun _ _ _ _ _ => le_rfl
  death_mono := fun _ _ _ _ h => h
  birth_pos := fun _ _ => one_pos
  death_zero := le_rfl
  death_pos := fun _ h => h

example : Tendsto (fun n : ℕ => singular.reachFirst n ⌊(1 : ℝ) * n⌋₊ 1) atTop (𝓝 1) := by
  have h := singular.invasion_and_barrier (κ := 1) one_pos (fun _ _ hx => hx) rfl
    (fun _ hx => hx) (fun _ => by simp [singular])
  have hv : singular.V (exp 1) = 0 := by
    simp [Rates.V, singular]
  have hx := one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)
  simpa only [singular, zero_div, pow_one, sub_zero] using
    ((h.2.2.2.2 (exp 1) hx hv).1 1 one_pos hx 1 le_rfl).2

end StochasticLogisticTest
