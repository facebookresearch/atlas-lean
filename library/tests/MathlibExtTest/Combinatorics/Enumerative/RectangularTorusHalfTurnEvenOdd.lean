/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenOdd
import MathlibExt.Combinatorics.Enumerative.TorusHalfTurnEnumeration

/-! # Tests for half-turn fixed tilings of even-by-odd rectangular tori -/

open MetaMathlibExt

-- With two exchanged designs on a 2 × 1 torus, the unshifted half-turn admits two
-- tilings of its one cell pair. The other shift has two fixed cells and admits none.
example : torusShiftSum 2 1 (cellR2 2 1) (Equiv.swap (0 : Fin 2) 1) = 2 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- On a 4 × 1 torus, the two even shifts have two cell pairs each. The two odd shifts
-- have one pair each and two fixed cells, which must use the unique unswapped design.
-- With three designs the total is 2 * 9 + 2 * 3 = 24.
example : torusShiftSum 4 1 (cellR2 4 1) (Equiv.swap (0 : Fin 3) 1) = 24 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- On a 2 × 3 torus, each of the three vertical shifts combines with the even horizontal
-- shift to give three cell pairs; the odd horizontal shift again rules out all tilings.
example : torusShiftSum 2 3 (cellR2 2 3) (Equiv.swap (0 : Fin 2) 1) = 24 := by
  rw [torusShiftSum_cellR2_eq_sum_card_filter]
  decide +kernel

-- Apply the formula on a board with both side lengths greater than one.
example : 2 * torusShiftSum 2 3 (cellR2 2 3) (Equiv.swap (0 : Fin 3) 1) =
    6 * (3 ^ 3 + 3 ^ 2 * tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 ^ 2) := by
  rw [rectangularTorus_r2_even_odd 2 3 _ (by simp [sq]) (by decide) (by decide), Fintype.card_fin]
