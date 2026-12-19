/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Reliability.IntegratedHazardClock
import MathlibExt.Probability.Reliability.HazardRate
import Mathlib.Tactic.NormNum

/-! # Endpoint and orientation checks for integrated hazard clocks -/

public section

open MeasureTheory Set ProbabilityTheory.IntegratedHazardClock
open scoped ENNReal

-- A positive integral makes the raw formula exceed one before the start. A zero rate does not.
example : survival (fun _ => 1) 3 2 = Real.exp 1 ∧ survival (fun _ => 0) 3 2 = 1 := by
  norm_num [survival]

example : wait (fun _ => 0) 3 0 = 0 ∧
    wait (fun _ => 0) 3 ⟨1 / 2, by norm_num⟩ = ⊤ := by
  classical
  constructor
  · have h := (wait_le_iff (h := fun _ => 0) (τ := 3) (fun _ _ => le_rfl)
      (fun _ _ => intervalIntegrable_const) le_rfl 0).2 (by simp [survival])
    simpa using h
  · norm_num [wait, survival]

example (h : ℝ → ℝ) (τ : ℝ) : wait h τ (1 : unitInterval) = ⊤ := by
  classical
  simp only [wait]
  split_ifs with hS
  · obtain ⟨s, _, hs⟩ := hS
    change (1 : ℝ) ≤ 1 - survival h τ s at hs
    exact False.elim (by linarith [show 0 < survival h τ s from Real.exp_pos _])
  · rfl

example (r : Empty → ℝ → ℝ) (u : Empty → unitInterval) : nextWait r 3 u = ∞ := by
  simp [nextWait]

-- The density of the intensity measure takes the positive part; reversing the epoch empties it.
example : epochIntensity (fun _ => -1) 2 4 = 0 ∧ epochIntensity (fun _ => 5) 4 2 = 0 := by
  norm_num [epochIntensity, Ioc_eq_empty_of_le (by norm_num : (2 : ℝ) ≤ 4)]

-- Infinite total intensity is about the probability at infinity, not the outcome at u = 1.
example : volume {u | wait (fun _ => 2) 3 u = ⊤} = 0 := by
  apply volume_wait_top_of_divergent_intensity (fun _ _ => by norm_num)
    (fun _ _ => intervalIntegrable_const)
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.eventually_ge_atTop (b / 2 + 3)] with x hx
  linarith

-- The promoted calculus identity applies on reversed intervals and to signed integrands.
example : (∫ u in (3 : ℝ)..1, (-1 : ℝ) * Real.exp (-(∫ _ in (3 : ℝ)..u, (-1 : ℝ)))) =
    1 - Real.exp (-2) := by
  rw [ProbabilityTheory.integral_mul_exp_neg_integral intervalIntegrable_const]
  norm_num
