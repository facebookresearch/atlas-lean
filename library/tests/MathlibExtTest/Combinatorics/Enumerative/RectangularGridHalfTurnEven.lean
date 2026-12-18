/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridTilingComputations
import MathlibExt.Combinatorics.Enumerative.RectangularGridHalfTurnEven

/-! # Tests for half-turn fixed tilings of even-area rectangular grids -/

open MetaMathlibExt

-- On each two-cell board the half-turn exchanges the cells. With the tile swap, the only
-- fixed assignments are (0, 1) and (1, 0). Enumerate them without using the closed formula.
example : fixedTilingCount (cellR2 2 1) (Equiv.swap (0 : Fin 2) 1) = 2 := by
  rw [fixedTilingCount_eq_card_filter]
  simp_rw [cellR2_eq_natCast]
  decide +kernel

example : fixedTilingCount (cellR2 1 2) (Equiv.swap (0 : Fin 2) 1) = 2 := by
  rw [fixedTilingCount_eq_card_filter]
  simp_rw [cellR2_eq_natCast]
  decide +kernel

-- There are two cell pairs on the 2 × 2 board, each with three choices under the identity.
example : fixedTilingCount (cellR2 2 2) (1 : Equiv.Perm (Fin 3)) = 9 := by
  rw [fixedTilingCount_eq_card_filter]
  simp_rw [cellR2_eq_natCast]
  decide +kernel

-- A client can use the formula on a larger, nonsquare board without enumerating assignments.
example : fixedTilingCount (cellR2 3 4) (Equiv.swap (0 : Fin 2) 1) = 64 := by
  rw [rectangularGrid_r2_even 3 4 _ (by simp [sq]) (by decide)]
  decide
