/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.FourthPowerGap

open MathlibExt.NumberTheory.SmoothNumberGaps

-- The bound applies to both a rational and an irrational fourth root.
example (H : ℕ) :
    ∃ N : ℕ, ∀ u v : ℕ, v ^ 4 < u ^ 4 → u ^ 4 ≤ v ^ 4 + H → v ^ 4 ≤ N := by
  simpa using fourth_power_gap_bound (A := 1) (D := 1) (by decide) (by decide) H

example (H : ℕ) :
    ∃ N : ℕ, ∀ u v : ℕ, 2 * v ^ 4 < u ^ 4 → u ^ 4 ≤ 2 * v ^ 4 + H →
      2 * v ^ 4 ≤ N := by
  simpa using fourth_power_gap_bound (A := 1) (D := 2) (by decide) (by decide) H
