/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.SetIntegralHigherMoments
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Set Real
open scoped ENNReal

-- A square-root set bound with constant two puts at most a quarter unit of mass above level four,
-- including points exactly equal to the threshold.
example {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ s : Set ℝ, MeasurableSet s → volume s < ∞ →
    (∫ x in s, ‖f x‖) ≤ 2 * volume.real s ^ (1 / 2 : ℝ)) :
    volume {x | 4 ≤ ‖f x‖} ≤ ENNReal.ofReal (1 / 4) := by
  have H := superlevel_le_of_setIntegral_power_bound hf (C := 2) (by norm_num)
    (α := 1 / 2) (by constructor <;> norm_num) h (t := 4) (by norm_num)
  convert H using 1
  norm_num [Real.rpow_two]

-- The measure need not be finite, nor the target scalar: on counting measure a square-root
-- bound together with global integrability gives a finite moment of order three halves
-- for a pair-valued sequence.
example {f : ℕ → ℝ × ℝ} (hf : Integrable f Measure.count)
    (h : ∀ s : Set ℕ, MeasurableSet s → Measure.count s < ∞ →
      (∫ n in s, ‖f n‖ ∂Measure.count) ≤ Measure.count.real s ^ (1 / 2 : ℝ)) :
    MemLp f (ENNReal.ofReal (3 / 2)) Measure.count := by
  apply memLp_of_setIntegral_power_bound hf (C := 1) zero_lt_one (α := 1 / 2)
    (by constructor <;> norm_num) (fun s hs hfin ↦ by simpa using h s hs hfin)
  constructor <;> norm_num

-- The existence result also applies to the zero function, with the bound on all Borel sets,
-- including those of infinite measure.
example : ∃ p : ℝ, 1 < p ∧ MemLp (fun _ : ℝ ↦ (0 : ℝ)) (ENNReal.ofReal p) volume := by
  apply exists_memLp_gt_one_of_borel_setIntegral_power (integrable_zero ℝ ℝ volume)
  exact ⟨1, 1 / 2, zero_lt_one, by constructor <;> norm_num, fun s _ ↦ by simp⟩
