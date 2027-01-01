/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.LargeCover
import Mathlib.Tactic

open Filter MathlibExt.NumberTheory.GapCover

example : ∀ᶠ R : ℕ in atTop, IntervalCover (10000 * R ^ 100) (coverLength 500 R) :=
  eventually_intervalCover (by norm_num)

example : ∀ᶠ R : ℕ in atTop, IntervalCover (10000 * R ^ 100) (10000 * R ^ 100) := by
  filter_upwards [eventually_intervalCover (by norm_num : (0 : ℝ) < 1),
    eventually_lengthBounds (by norm_num : (0 : ℝ) < 1) 1 100] with R h hl
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun n hn => hr n (Finset.Icc_subset_Icc le_rfl
    (by rw [show 10000 = 100 * 100 by decide, mul_assoc]; exact hl.lower) hn)⟩
