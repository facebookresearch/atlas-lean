/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.GapScale
import Mathlib.Tactic

open Filter Real MathlibExt.NumberTheory.GapCover

example : siftStart 3 = 9 := by norm_num [siftStart]

example : ∀ᶠ R : ℕ in atTop, (log R) ^ 2 ≤ (siftEnd (log R) : ℝ) := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    eventually_largeScale, eventually_gt_atTop 0] with R H hR
  exact H.start_bounds.1.trans (Nat.cast_le.mpr (H.endpoints hR).2.1)
