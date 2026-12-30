/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.DeterministicTilingPuzzle
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for deterministic tiling puzzles

Three puzzles on three tiles probe the order of the arguments of the tiling function and the
solvability of a puzzle whose rule never leaves the tile of the edges.
-/

namespace CSLibExtTest.Computability.Decidability.DeterministicTilingPuzzle

open Cslib.Decidability Cslib.Decidability.DeterministicTilingPuzzle

/-- A puzzle whose rule reads only the tile to the left: `1` after an edge tile, `2` otherwise. -/
def leftPuzzle : DeterministicTilingPuzzle (Fin 3) where
  rule K _ _ _ := if K = 0 then 1 else 2
  edge := 0
  ok := 2
  edge_ne_ok := by decide

/-- A puzzle whose rule reads only the tile directly below: `1` above an edge tile, else `2`. -/
def belowPuzzle : DeterministicTilingPuzzle (Fin 3) where
  rule _ _ M _ := if M = 0 then 1 else 2
  edge := 0
  ok := 2
  edge_ne_ok := by decide

/-- A puzzle whose rule always gives the edge tile. -/
def edgePuzzle : DeterministicTilingPuzzle (Fin 3) where
  rule _ _ _ _ := 0
  edge := 0
  ok := 2
  edge_ne_ok := by decide

-- The first tile off the edges reads the edge tile to its left.
example : leftPuzzle.tiling 1 1 = 1 := by
  rw [tiling_succ_succ, tiling_zero_left]
  rfl

-- The next tile of row 1 reads the tile `1` to its left, which gives `ok`.
example : leftPuzzle.tiling 2 1 = 2 := by
  rw [tiling_succ_succ, tiling_succ_succ, tiling_zero_left]
  rfl

-- So the puzzle that reads the tile to the left is solvable.
example : leftPuzzle.Solvable := by
  rw [solvable_iff]
  refine ⟨2, 1, ?_⟩
  rw [tiling_succ_succ, tiling_succ_succ, tiling_zero_left]
  rfl

-- Reading the tile directly below, every positive column of row 1 is `1`, since row 0 is the edge
-- tile.
example (m : ℕ) : belowPuzzle.tiling (m + 1) 1 = 1 := by
  simp only [tiling_succ_succ, tiling_zero_bottom]
  rfl

-- Row 2 then reads `1` below its first tile off the edge, which gives `ok`.
example : belowPuzzle.tiling 1 2 = 2 := by
  simp only [tiling_succ_succ, tiling_zero_left, tiling_zero_bottom]
  rfl

-- A rule that always gives the edge tile leaves the tiling constant, so `ok` never occurs.
example : ¬ edgePuzzle.Solvable := by
  have h : edgePuzzle.tiling = fun _ _ ↦ 0 :=
    (edgePuzzle.eq_tiling (f := fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rw [solvable_iff, h]
  rintro ⟨m, n, hmn⟩
  have h02 : (0 : Fin 3) = 2 := hmn
  exact absurd h02 (by decide)

end CSLibExtTest.Computability.Decidability.DeterministicTilingPuzzle
