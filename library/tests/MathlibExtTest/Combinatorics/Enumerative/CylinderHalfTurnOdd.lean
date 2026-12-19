/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnOdd
import MathlibExt.Combinatorics.Enumerative.ThreeCellRowHalfTurn
import Mathlib.Tactic.NormNum

/-! # Tests for half-turn tilings of odd-by-odd cylinders -/

open MetaMathlibExt

private abbrev swapDesigns : Equiv.Perm (Fin 3) := Equiv.swap 0 1

-- With shift 1 on the 3 × 1 cylinder, column 2 is fixed and columns 0 and 1 form a pair.
example : ∀ x : ZMod 3, x = -1 - (x + 1) ↔ x = 2 := by decide

-- Enumerate all assignments at each shift. Each shift contributes three: design 2 on
-- the fixed cell and one free choice for the pair. There are three shifts.
example : cylinderShiftSum 3 1 (cellR2 3 1) swapDesigns = 9 := by
  rw [cylinderShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- Compute the right side separately. On the unshifted 1 × 3 grid the three enumerated
-- assignments give one fixed design after accounting for the three choices on the pair.
example : 3 * Fintype.card (Fin 3) ^ ((3 * 1 - 1) / 2) * tileFixedCount swapDesigns 1 = 9 := by
  have hcount : fixedTilingCount (cellR2 1 3) swapDesigns = 3 := by
    rw [fixedTilingCount_cellR2_one_three_eq_card]
    decide
  have hgrid := rectangularGrid_r2_odd 1 3 swapDesigns (by simp [sq, swapDesigns]) (by decide)
  rw [hcount] at hgrid
  norm_num [Fintype.card_fin] at hgrid ⊢
  omega

example : cylinderShiftSum 3 1 (cellR2 3 1) swapDesigns =
    3 * Fintype.card (Fin 3) ^ ((3 * 1 - 1) / 2) * tileFixedCount swapDesigns 1 :=
  cylinder_r2_odd_odd 3 1 swapDesigns (by simp [sq, swapDesigns]) (by decide) (by decide)
