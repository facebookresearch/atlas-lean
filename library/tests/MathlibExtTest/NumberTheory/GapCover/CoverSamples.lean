/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.CoverSamples
import Mathlib.Tactic

open Filter Real MathlibExt.NumberTheory.GapCover

example : targetFactor 2 3 = 1200 := by decide

example : ∃ k w : ℕ, 0 < k ∧ 0 < w ∧ ∀ᶠ R : ℕ in atTop,
    ∀ y : ℕ, 100 * (targetFactor k w * R ^ 100) ≤ y → y ≤ R ^ 200 →
      BoxShape (gapPrimes (R ^ 100) (100 * R ^ 100))
        (gapPrimes (targetFactor k w * R ^ 100) y) w k y := by
  obtain ⟨k, w, hk, hw, h⟩ := cover_samples (by norm_num : (0 : ℝ) < 20)
    (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨k, w, hk, hw, ?_⟩
  filter_upwards [h] with R hR y hy hy'
  exact (hR y hy hy').1
