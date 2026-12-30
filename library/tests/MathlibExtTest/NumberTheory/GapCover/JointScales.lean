/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.JointScales
import Mathlib.Tactic

open Filter Real MathlibExt.NumberTheory.GapCover

example : ∀ᶠ R : ℕ in atTop, JointLaw (siftPrimes R) 3 (R ^ 100) (1 / 100) := by
  filter_upwards [eventually_jointLaw 3 (by norm_num : 0 < (1 / 100 : ℝ)) (by norm_num),
    eventually_gt_atTop 0] with R h hr
  exact h (R ^ 100) (by positivity) (Nat.pow_le_pow_right hr (by decide))

example : ∀ᶠ R : ℕ in atTop, SiftBounds R 10 →
    (3 : ℝ) ^ 2 * ((R : ℝ) ^ 6 / (R ^ 100 : ℕ)) ≤
      1 / 100 * (survival (siftPrimes R) ^ 3) ^ 2 := by
  filter_upwards [eventually_neighbors 3 (by norm_num : (0 : ℝ) < 10)
    (by norm_num : 0 < (1 / 100 : ℝ))] with R h hs
  simpa using h hs _ le_rfl
