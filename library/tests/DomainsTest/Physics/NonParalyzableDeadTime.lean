/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.NonParalyzableDeadTime

/-! # Tests for the non-paralyzable dead-time correction -/

open Filter Topology Set WantedExt.Physics

-- With dead time `1 / 2`, every recorded rate in `[0, 2)` comes from exactly one true rate.
example (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 2) : ∃! n : ℝ, 0 ≤ n ∧ n / (1 + n * (1 / 2)) = r := by
  have h := (nonParalyzable_deadTime (τ := 1 / 2) (by norm_num)).2.1.1
  obtain ⟨n, hn, hnr⟩ := h.surjOn (by norm_num; exact hr)
  exact ⟨n, ⟨hn, hnr⟩, fun k ⟨hk, hkr⟩ => h.injOn hk hn (hkr.trans hnr.symm)⟩

-- The correction formula sends the recorded rate `1` to the true rate `2`, which is recorded
-- as `1`.
example : (1 : ℝ) / (1 - 1 * (1 / 2)) = 2 ∧ (2 : ℝ) / (1 + 2 * (1 / 2)) = 1 := by
  have h := ((nonParalyzable_deadTime (τ := 1 / 2) (by norm_num)).2.1.2.2 1
    ⟨zero_le_one, by norm_num⟩).2
  have h2 : (1 : ℝ) / (1 - 1 * (1 / 2)) = 2 := by norm_num
  rw [h2] at h
  exact ⟨h2, h⟩

-- Recorded rates stay below the saturation rate `2` but eventually exceed `19 / 10`.
example : (∀ n : ℝ, 0 ≤ n → n / (1 + n * (1 / 2)) < 2) ∧
    ∀ᶠ n in atTop, (19 / 10 : ℝ) < n / (1 + n * (1 / 2)) := by
  have h := (nonParalyzable_deadTime (τ := 1 / 2) (by norm_num)).1
  refine ⟨fun n hn => ?_, h.2.2.2.eventually_const_lt (by norm_num)⟩
  have := h.2.2.1 n hn
  norm_num at this ⊢
  exact this

-- At true rate `2` with dead time `1 / 2`, half of the events are lost, which is the fraction
-- of time the counter is dead.
example : ((2 : ℝ) - 2 / (1 + 2 * (1 / 2))) / 2 = 2 / (1 + 2 * (1 / 2)) * (1 / 2) ∧
    ((2 : ℝ) - 2 / (1 + 2 * (1 / 2))) / 2 = 1 / 2 := by
  have h := (nonParalyzable_deadTime (τ := 1 / 2) (by norm_num)).2.2 2 (by norm_num)
  exact ⟨h.1.trans h.2, by norm_num⟩

-- Without a positive dead time the saturation bound fails: for `τ = 0`, where `1 / 0` reads
-- as `0`, the recorded rate of the zero true rate is not below `1 / τ`.
example : ¬ ((0 : ℝ) / (1 + 0 * 0) < 1 / 0) := by norm_num
