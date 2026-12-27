/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.PycnoclineVolumeBalance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Positive and excluded pycnocline depths

Exact transport examples distinguish positive cubic roots from admissible depths.

## i. Overview

The first set of parameters gives northern sinking `D²`, eddy return `D`, wind supply 4
and tropical upwelling `4 / D`. At depth 2 these transports are 4, 2, 4 and 2.
A negative density contrast is then tested with and without a northern response.

## ii. Key results

The first balance selects depth 2 uniquely. Two positive algebraic roots are excluded
by reversed flow. With zero northern response a negative contrast is compatible with
balance. Vanishing coefficients can give either all positive depths or none.

## iii. Table of contents

- A. Four active transports
- B. Signed density contrast and zero coefficients

## iv. References

- `PhyslibExt.EarthScience.PycnoclineVolumeBalance`
-/

open PhyslibExt.EarthScience.PycnoclineVolumeBalance

/-! ## A. Four active transports -/

example (D : ℝ) (hD : 0 < D) :
    1 / 4 * 2 * 2 * D ^ 2 + 1 * D = 4 + 4 / D ↔
      1 / 4 * 2 * 2 * D ^ 3 + 1 * D ^ 2 - 2 * 2 * D - 4 = 0 := by
  apply volume_balance_iff (Kv := 1 / 2) (Au := 8) (Lx := 6) (τ := 4) (ρ := 3) (f := 2) hD
  all_goals first | positivity | norm_num

example (d : ℝ) : IsBalanced 1 1 4 4 d ↔ d = 2 := by
  have hu : ∃! d, IsBalanced 1 1 4 4 d :=
    existsUnique_depth (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ : IsBalanced 1 1 4 4 2 := by norm_num [IsBalanced]
  exact ⟨fun h => hu.unique h h₂, fun h => h.symm ▸ h₂⟩

/-! ## B. Signed density contrast and zero coefficients -/

example :
    (∀ d : ℝ, d = 1 ∨ d = 2 → -1 * d ^ 3 + 3 * d ^ 2 - 2 * d - 0 = 0) ∧
    ¬∃ d, IsBalanced (-1) 3 2 0 d := by
  constructor
  · rintro d (rfl | rfl) <;> norm_num
  · have h := classify_depths (A := -1) (B := 3) (W := 2) (U := 0)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h

example : IsBalanced (0 * 2 * (-3)) 2 0 8 2 := by
  rw [isBalanced_iff]
  norm_num

example : ∀ d, IsBalanced 0 0 0 0 d ↔ 0 < d := by
  simpa using classify_depths (A := 0) (B := 0) (W := 0) (U := 0) le_rfl le_rfl le_rfl

example : ¬∃ d, IsBalanced 0 0 2 0 d := by
  have h := classify_depths (A := 0) (B := 0) (W := 2) (U := 0) le_rfl (by norm_num) le_rfl
  norm_num at h ⊢
  exact h
