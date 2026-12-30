/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.CoverBudget
import Mathlib.Tactic

open Real MathlibExt.NumberTheory.GapCover

example {R y : ℕ} (hc : RangeCounts R) (hb : SiftBounds R 8)
    (hl : LengthBounds 1 384000 100 R y) :
    2 * 384000 * survival (siftPrimes R) ≤ 640 * 384000 * 384000 * log R *
      (gapPrimes (R ^ 100) (100 * R ^ 100)).card / (64 * y) :=
  (cover_budget (k := 3) (ε := 1 / 10000000) hc le_rfl hb (by norm_num)
    (by norm_num) (by decide) hl le_rfl (by norm_num) (by norm_num) (by norm_num)).1
