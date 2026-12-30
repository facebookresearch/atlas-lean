/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxiesHardness
import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Completeness
import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Soundness

/-! # Tests for the reduction from SAT to RECTANGULAR SPIRAL GALAXIES and for the board of a
matrix -/

namespace CSLibExtTest.Complexity.NPComplete.RectangularSpiralGalaxiesHardness

open MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies
open MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

-- The theorem statement, with its exact type.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec rectangularSpiralGalaxiesDec :=
  satDec_polyManyOneRed_rectangularSpiralGalaxies

/-- The board of the smallest matrix whose column has a true entry, in the first row. -/
example : WellFormed (puzzle (8 * (2 * 1) + 2) (12 * 1 + 5) (free (fun i _ => i == 0) (2 * 1) 1)) ∧
    RectangularSpiralGalaxiesFeasible
      (puzzle (8 * (2 * 1) + 2) (12 * 1 + 5) (free (fun i _ => i == 0) (2 * 1) 1)) :=
  ⟨MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.wellFormed_board (by decide) (by decide),
    feasible_of_rows (n := 1) (fun i => i == 0) (by decide) (by decide)⟩

/-- A column without a true entry makes the board unsolvable. -/
example : ¬ RectangularSpiralGalaxiesFeasible
    (puzzle (8 * (2 * 1) + 2) (12 * 1 + 5) (free (fun _ _ => false) (2 * 1) 1)) := fun h => by
  obtain ⟨t, -, ht⟩ := exists_rows_of_feasible (n := 1) h
  obtain ⟨i, -, hi, -⟩ := ht 0 (by decide)
  exact absurd hi (by decide)

/-- Two columns that need the first and the second of two joined rows make the board
unsolvable. -/
example : ¬ RectangularSpiralGalaxiesFeasible
    (puzzle (8 * (2 * 1) + 2) (12 * 2 + 5) (free (fun i j => i == j) (2 * 1) 2)) := fun h => by
  obtain ⟨t, hturn, ht⟩ := exists_rows_of_feasible (n := 1) h
  obtain ⟨i, -, hi, h₀⟩ := ht 0 (by decide)
  obtain ⟨j, -, hj, h₁⟩ := ht 1 (by decide)
  obtain rfl : i = 0 := by simpa using hi
  obtain rfl : j = 1 := by simpa using hj
  have := hturn 0 (by decide)
  simp_all

/-- The free cells of a tile whose entry is false, and the two more of a tile whose entry is
true. -/
example : (List.range 8).map (fun a => (List.range 12).filter (tile false a)) =
    [[], [2, 4, 8, 10], [5, 7, 9], [4, 10], [1, 3, 5, 9, 11], [2, 4, 8, 10], [3, 5, 9, 11],
      [2, 8]] ∧ (List.range 12).filter (tile true 3) = [4, 6, 8, 10] := by
  decide

end CSLibExtTest.Complexity.NPComplete.RectangularSpiralGalaxiesHardness
