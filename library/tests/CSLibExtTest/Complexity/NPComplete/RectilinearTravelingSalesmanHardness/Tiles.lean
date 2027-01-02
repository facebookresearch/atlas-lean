/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Tiles

/-! # Tests for seams on the grid -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

example (p : Cell) (d : Fin 4) :
    (lane p d 1).Tight (lane (p + step d) (d + 2) 8) := lane_seam p d _ _ rfl

-- Matching lane numbers without reversing them would miss.
example : (lane (0, 0) 1 1).Far (lane (1, 0) 3 1) := by decide

-- Diagonal cells cannot supply the same outside neighbor.
example (y : Diamond) (hy : Fits (1, 1) y) : (lane (0, 0) 1 2).Far y := by
  by_contra h
  have h₁ := lane_fits (0, 0) 1 2 (by decide)
  have h₂ := lane_fits (1, 0) 3 7 (by decide)
  have he := h₁.unique hy h₂ (by decide) (by decide) h (by decide)
  exact (by decide : (1, 1) ≠ ((1, 0) : Cell)) (hy.cell_eq h₂ (congrArg Diamond.pos he))

example (x : Shape.wne.Slot) :
    Wire ((Shape.wne.spoke x true).points.map (place (1, -3) 2)) :=
  (Route.wire (Shape.wne.spoke_check x true).1).place_map _ _
