/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.HPAIntegrateAndFire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the integrate-and-fire HPA model

Check admissibility of the simulated clock, the CRH restart, the first hit and the
stationary regime in which no reset occurs, even at the initial time.
-/

noncomputable section

open Filter Set Topology
open Biology.Physiology.HPAIntegrateAndFire

example (tc : ℝ) : Function.Periodic (simulatedCircadian tc) 1440 := by
  intro t
  unfold simulatedCircadian
  rw [show 2 * Real.pi / 1440 * (t + 1440 - tc) =
    2 * Real.pi / 1440 * (t - tc) + 2 * Real.pi by ring, Real.cos_add_two_pi]

example (tc t : ℝ) : 0 ≤ simulatedCircadian tc t := by
  unfold simulatedCircadian
  linarith [Real.cos_le_one (2 * Real.pi / 1440 * (t - tc))]

variable {p : Parameters} {Hc H Fv A C V : ℝ → ℝ} {time : ℕ → Option ℝ}

example (h : IsTrajectory p Hc H Fv A C V time) (n : ℕ) : H (n * p.Tr) = Hc (n * p.Tr) := by
  have hlt : (n : ℝ) * p.Tr < (n + 1 : ℝ) * p.Tr :=
    mul_lt_mul_of_pos_right (lt_add_one _) p.drive_pos.1
  rw [h.drive n _ ⟨le_rfl, hlt⟩, sub_self, mul_zero, Real.exp_zero, one_mul]

example (h : IsTrajectory p Hc H Fv A C V time) {t : ℝ} (ht : time 1 = some t) :
    0 < t ∧ V t = p.Δ ∧ (∀ u ∈ Ioo 0 t, V u < p.Δ) ∧ Tendsto V (𝓝[>] t) (𝓝 0) := by
  have hfirst : IsLeast {u | 0 < u ∧ V u = p.Δ} t := by
    have hnext := h.next 0
    rw [h.start, ht] at hnext
    exact hnext
  refine ⟨hfirst.1.1, hfirst.1.2, ?_, (h.reset t hfirst.1.1 hfirst.1.2).2⟩
  intro u hu
  exact lt_of_le_of_ne (h.state u hu.1.le).2.2.2 fun heq =>
    hu.2.not_ge (hfirst.2 ⟨hu.1, heq⟩)

private def equilibrium : Parameters where
  kc := 1
  kca := 1
  ka := 1
  kv := 1
  kah := 1
  kvh := 1
  A₀ := Real.exp 1
  V₀ := 1
  τ := 1
  Δ := 2
  feedback := cortisolFeedback ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩
  ks := 1
  Tr := 1
  kr := 1
  rates_pos := by norm_num
  stimulation_pos := by norm_num [Real.exp_pos]
  delay_pos := by norm_num
  threshold_pos := by norm_num
  feedback_decreasing := cortisolFeedback_strictAntiOn _ _
  shape_pos := by norm_num
  drive_pos := by norm_num

-- Both shapes agree at the constant potential 1, strictly between zero and threshold.
example (hshape : Fv = (fun v => Real.exp (-1 * v)) ∨ Fv = (fun v => v * Real.exp (-1 * v))) :
    IsTrajectory equilibrium (fun _ => 0) (fun _ => 0) Fv (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun n => if n = 0 then some 0 else none) where
  circadian_nonneg _ := le_rfl
  circadian_period _ := rfl
  drive _ _ _ := (mul_zero _).symm
  shape := hshape
  state := by norm_num [equilibrium, mem_Icc]
  initial := by norm_num [equilibrium]
  continuous_acth := continuousOn_const
  continuous_cortisol := continuousOn_const
  charging _ _ _ := continuousWithinAt_const
  start := rfl
  next := by intro n; cases n <;> norm_num [equilibrium]
  reset := by norm_num [equilibrium]
  cortisol := by
    intro t _ _
    norm_num [equilibrium]
    exact hasDerivAt_const _ _
  pituitary := by
    intro n t _ _ _
    have hv : Fv 1 = Real.exp (-1) := by rcases hshape with rfl | rfl <;> simp
    have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor <;> norm_num [equilibrium, cortisolFeedback, hv, hcancel] <;>
      exact hasDerivWithinAt_const _ _ _
