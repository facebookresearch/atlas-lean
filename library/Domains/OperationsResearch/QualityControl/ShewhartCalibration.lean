/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs

import Mathlib.Tactic.Linarith

/-! # Shewhart control limits with bounded reading error -/

@[expose] public section

namespace OperationsResearch.QualityControl

/-- **Shewhart signal from a calibrated reading.** Let `μ` be the center line, `h > 0`
the control multiplier, `σ > 0` the standard deviation, and `ε ≥ 0` the calibration
error bound. A true value signals when its distance from `μ` exceeds `h * σ`. A reading
within `ε` of the true value certifies a signal if its distance from `μ` exceeds
`h * σ + ε`, and certifies no signal if that distance is at most `h * σ - ε`. In the
remaining band both a signal and a nonsignal are consistent with the reading and the same
error bound. The control-limit convention is from the NIST/SEMATECH *e-Handbook of
Statistical Methods*, §6.3.2. -/
theorem shewhart_signal_of_calibrated_reading (μ reading : ℝ) {h σ ε : ℝ}
    (hh : 0 < h) (hσ : 0 < σ) (hε : 0 ≤ ε) :
    (∀ x : ℝ, |reading - x| ≤ ε →
      (h * σ + ε < |reading - μ| → h * σ < |x - μ|) ∧
      (|reading - μ| ≤ h * σ - ε → |x - μ| ≤ h * σ)) ∧
    (h * σ - ε < |reading - μ| → |reading - μ| ≤ h * σ + ε →
      (∃ x : ℝ, |reading - x| ≤ ε ∧ h * σ < |x - μ|) ∧
      (∃ x : ℝ, |reading - x| ≤ ε ∧ |x - μ| ≤ h * σ)) := by
  have hr : 0 ≤ h * σ := mul_nonneg hh.le hσ.le
  constructor
  · intro x hcal
    have hd := abs_abs_sub_abs_le_abs_sub (reading - μ) (x - μ)
    rw [sub_sub_sub_cancel_right] at hd
    obtain ⟨hout, hin⟩ := abs_sub_le_iff.mp (hd.trans hcal)
    constructor <;> intro hbound <;> linarith
  · intro hlo hhi
    constructor
    · rcases lt_abs.mp hlo with hu | hl
      · exact ⟨reading + ε, by simp [abs_of_nonneg hε], lt_abs.mpr (.inl (by linarith))⟩
      · exact ⟨reading - ε, by simp [abs_of_nonneg hε], lt_abs.mpr (.inr (by linarith))⟩
    · obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp hhi
      -- The larger lower endpoint belongs to both closed intervals.
      refine ⟨max (reading - ε) (μ - h * σ),
        abs_sub_le_iff.mpr ⟨sub_le_comm.mpr (le_max_left ..), ?_⟩,
        abs_sub_le_iff.mpr ⟨?_, sub_le_comm.mpr (le_max_right ..)⟩⟩
      all_goals exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

end OperationsResearch.QualityControl
