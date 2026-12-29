/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RecursivePaletteRamsey

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open SimpleGraph

-- At H = a = 2 the ceiling gives w = 3, so the first palette index is exactly 52.
example : ((2 : ℝ) / Real.exp 4) ^ 52 ≤ multicolorTriangleRamseyNumber 52 := by
  have hw : ⌈2 * (2 : ℝ) * Real.log 2⌉₊ = 3 := by
    apply (Nat.ceil_eq_iff (by decide)).mpr
    norm_num
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have h := multicolorTriangleRamseyNumber_recursivePalette_lower 2 2 (by decide) (by decide)
    (by norm_num; linarith [Real.log_two_lt_d9])
  norm_num at hw h
  simpa only [hw] using h

-- Different admissible widths at the same alphabet size give separate stage bounds.
example (H a : ℕ) (hH : 2 ≤ H) (ha : 2 ≤ a) (hlog : Real.log (H : ℝ) ≤ a) :
    let w := ⌈2 * (H : ℝ) * Real.log H⌉₊
    let q := H * (a + 1) * (w * (w + 1) + 1)
    ((H : ℝ) / Real.exp 4) ^ q ≤ multicolorTriangleRamseyNumber q := by
  apply multicolorTriangleRamseyNumber_recursivePalette_lower H (a + 1) hH (by omega)
  exact hlog.trans (by exact_mod_cast Nat.le_succ a)

-- Over the alphabet `[2]` with words of length `1`, the row reading the single letter of each
-- column displays both symbols on the only pair of distinct columns.
example : RecursivePalette.IsSaturated (H := 2) (m := 1) (s := 1) (fun _ z => z 0) := by
  rw [RecursivePalette.isSaturated_iff]; decide

-- A constant row displays one symbol only.
example : ¬ RecursivePalette.IsSaturated (H := 2) (m := 1) (s := 1) (fun _ _ => 0) := by
  rw [RecursivePalette.isSaturated_iff]; decide

-- A matrix without rows is not saturated once there are `m + 1` distinct columns.
example : ¬ RecursivePalette.IsSaturated (H := 2) (m := 1) (s := 0) (fun _ z => z 0) := by
  rw [RecursivePalette.isSaturated_iff]; decide

-- With words of length `0` there is one column, and one row with the only symbol of `[1]`
-- suffices.
example : RecursivePalette.IsSaturated (H := 1) (m := 0) (s := 1) (fun _ _ => 0) := by
  rw [RecursivePalette.isSaturated_iff]; decide
