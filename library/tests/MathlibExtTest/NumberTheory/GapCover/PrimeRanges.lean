/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.PrimeRanges
import Mathlib.Tactic

open Real MathlibExt.NumberTheory.GapCover

example {R : ℕ} (H : RangeCounts R) (hr : 100 ≤ R) :
    ((R : ℝ) ^ 100) / 5 ≤ log R * (gapPrimes (R ^ 100) (100 * R ^ 100)).card := by
  have hb : 100 * R ^ 100 ≤ R ^ 200 := by
    rw [show 200 = 100 + 100 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (hr.trans (Nat.le_self_pow (by decide) R))
  have h := H.band_lower le_rfl le_rfl hb
  push_cast at h
  linarith
