/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.CoverLength
import Mathlib.Tactic

open Filter Real MathlibExt.NumberTheory.GapCover

example : ∀ᶠ R : ℕ in atTop, 100 * (500 * R ^ 100) ≤ coverLength 2 R ∧
    coverLength 2 R ≤ R ^ 100 * siftStart (log R) := by
  filter_upwards [eventually_lengthBounds (by norm_num : (0 : ℝ) < 2) 1 500] with R h
  exact ⟨h.lower, h.prod⟩

example (R : ℕ) : 2 * (R : ℝ) ^ 100 * stretch (log R) ≤ coverLength 2 R :=
  Nat.le_ceil _
