/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ApproximateCorrelatedSmoothness
import Mathlib.Tactic.NormNum

/-!
# Regression tests for the additive smoothness bound

An additive two-player game has a point mass whose two players have different switching errors.
At the zero-cost comparison profile the bound is attained, and reducing only the first player's
error invalidates the switching equilibrium.
-/

open Finset MathlibExt.GameTheory.CorrelatedEquilibrium MathlibExt.GameTheory.NoRegretDynamics

namespace ApproximateCorrelatedSmoothnessTests

private noncomputable def errors (i : Fin 2) : ℝ := if i = 0 then 2 else 3

private noncomputable def cost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if s i = 1 then errors i else 0

private def high : Fin 2 → Fin 2 := fun _ => 1

private def low : Fin 2 → Fin 2 := fun _ => 0

private noncomputable def mass (s : Fin 2 → Fin 2) : ℝ := if s = high then 1 else 0

private theorem sum_mass (f : (Fin 2 → Fin 2) → ℝ) : ∑ s, mass s * f s = f high := by
  simp [mass, ite_mul]

private theorem cost_nonneg (i : Fin 2) (s : Fin 2 → Fin 2) : 0 ≤ cost i s := by
  unfold cost errors
  split_ifs <;> norm_num

private theorem isSwitchingCorrelatedEq_mass : IsSwitchingCorrelatedEq cost mass errors := by
  refine ⟨⟨fun s => ?_, ?_⟩, fun i f => ?_⟩
  · unfold mass
    split_ifs <;> norm_num
  · simpa only [mul_one] using sum_mass (fun _ => 1)
  · rw [sum_mass, sum_mass]
    have h := cost_nonneg i (Function.update high i (f (high i)))
    simpa [cost, high, add_comm] using add_le_add_left h (errors i)

private theorem isSmooth_cost : IsSmooth cost 1 0 := by
  intro s t
  simp [socialCost, cost]

example : ∑ s, mass s * socialCost cost s = 5 := by
  rw [sum_mass]
  norm_num [socialCost, Fin.sum_univ_two, cost, errors, high]

example : (∑ s, mass s * socialCost cost s) ≤ 5 := by
  have h := isSwitchingCorrelatedEq_mass.expected_socialCost_le isSmooth_cost (by norm_num) low
  norm_num [socialCost, Fin.sum_univ_two, cost, errors, low] at h ⊢
  exact h

example : ¬IsSwitchingCorrelatedEq cost mass (fun i => if i = 0 then 1 else 3) := by
  intro h
  have hbad := h.2 0 (fun _ => 0)
  rw [sum_mass, sum_mass] at hbad
  norm_num [cost, errors, high] at hbad

end ApproximateCorrelatedSmoothnessTests
