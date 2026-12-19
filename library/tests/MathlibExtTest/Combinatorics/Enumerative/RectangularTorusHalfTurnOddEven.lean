/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnOddEven
import MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration

/-! # Checks of the odd-by-even torus half-turn count -/

open MetaMathlibExt

-- The unshifted half-turn exchanges the two cells; the other shift fixes both.
-- With one fixed design out of three this gives 3 + 1 = 4 tilings across the two shifts.
example : torusShiftSum 1 2 (cellR2 1 2) (Equiv.swap (0 : Fin 3) 1) = 4 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- With two exchanged designs, shifts fixing cells contribute nothing. Each of the
-- three shifts that pair all six cells contributes 2^3 tilings.
example : torusShiftSum 3 2 (cellR2 3 2) (Equiv.swap (0 : Fin 2) 1) = 24 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

example : 2 * torusShiftSum 3 2 (cellR2 3 2) (Equiv.swap (0 : Fin 3) 1) =
    6 * (3 ^ 3 + 3 ^ 2 * tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 ^ 2) := by
  rw [rectangularTorus_r2_odd_even 3 2 _ (by simp [sq]) (by decide) (by decide), Fintype.card_fin]
