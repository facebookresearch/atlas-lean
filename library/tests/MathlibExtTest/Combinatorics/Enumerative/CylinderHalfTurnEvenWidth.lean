/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnEvenWidth

/-! # Tests for half-turn fixed tilings of even-width, odd-height cylinders -/

open MetaMathlibExt

-- On the two-cell cylinder the two shifts give a swap and the identity on cells.
-- A design swap on two designs has no fixed design, so only the cell swap contributes.
example : cylinderShiftSum 2 1 (cellR2 2 1) (Equiv.swap (0 : Fin 2) 1) = 2 := by decide

-- With three designs the swap fixes one design; the identity cell map contributes one tiling.
example : cylinderShiftSum 2 1 (cellR2 2 1) (Equiv.swap (0 : Fin 3) 1) = 4 := by
  have h := cylinder_r2_m_odd_n_even 2 1 (Equiv.swap (0 : Fin 3) 1)
    (by simp [sq]) (by decide) (by decide)
  have hnum : 2 * (Fintype.card (Fin 3) ^ (2 * 1 / 2) +
      Fintype.card (Fin 3) ^ ((2 * 1 - 2) / 2) *
        tileFixedCount (Equiv.swap (0 : Fin 3) 1) 1 ^ 2) = 8 := by decide
  rw [hnum] at h
  omega

-- All designs are fixed by the identity, giving two assignments for the cell swap and four
-- for the identity cell map.
example : cylinderShiftSum 2 1 (cellR2 2 1) (1 : Equiv.Perm (Fin 2)) = 6 := by decide

-- Height three exercises nonzero vertical shifts in the torus reduction.
example : 2 * cylinderShiftSum 2 3 (cellR2 2 3) (Equiv.swap (0 : Fin 2) 1) = 16 := by
  rw [cylinder_r2_m_odd_n_even 2 3 _ (by simp [sq]) (by decide) (by decide)]
  decide
