/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board

-- Every cell, even on two boundaries, costs exactly four sites above its terminal count.
example (b : Board) (hr : 0 < b.rows) (hw : 0 < b.width) :
    b.instanceOf.2 + 1 = b.terminals.card + 4 * (b.rows * b.width) := by
  rw [card_terminals]
  have := Nat.mul_pos hr hw
  simp only [instanceOf]
  omega

-- The two columns of a single variable meet at the polarity link.
example (t : List Bool) :
    let b : Board := ⟨1, 1, t⟩
    place (0, 0) (25, 3) ∈ b.terminals ∧ place (0, 1) (0, 3) ∈ b.terminals := by
  intro b
  constructor
  · apply mem_piece (z := .above) (by simp [mem_cells, b, width])
    simp [b, mode, Patch.piece]
  · apply mem_piece (z := .above) (by simp [mem_cells, b, width])
    simp [b, mode, Patch.piece]
