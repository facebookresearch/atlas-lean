/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainedBlockMemNP

/-! # Boundary cases for the Chained Block verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ChainedBlock

open BitstringEncoding

example : chainedBlockDec ∈ Cslib.Complexity.NP := chainedBlock_mem_NP

-- An empty grid requires no blocks, so the empty table is accepted.
example : Accept ([], []) := by
  simp [Accept, WellFormed, Rules, Flood, Cell]

-- The board may not hide a clue by leaving its entry out of the table.
example : ¬ Accept ([[(false, 0), (true, 0)]], []) := by
  intro h
  simpa [black, marks] using h.2.1.1 (⟨0, by decide⟩, ⟨1, by decide⟩) rfl

-- A truncated frame does not decode as a grid.
example : chainedBlockDec [true] = false := by
  have hx : bitDecode (α := ChainedBlockInstance) [true] = none := rfl
  simp [chainedBlockDec, hx]

-- A block of two cells does not match a clue with the number 3.
example : ¬ Accept ([[(true, 3), (false, 0)]], [[(true, 0, 0, 0), (true, 0, 0, 1)]]) := by
  intro h
  have := h.2.2.1 (⟨0, by decide⟩, ⟨0, by decide⟩) rfl (by decide)
  rw [ncard_region] at this
  exact absurd this (by decide)

private abbrev grid : ChainedBlockInstance := List.replicate 3 (List.replicate 3 (false, 0))

private abbrev pos (r c : Fin 3) : Cell grid := (r, c)

-- Anchor at the top left and bottom right respectively. Swapping the axes and
-- negating the second coordinate takes a step down to a step left.
example : MatchAt (i := grid) (true, false, true) (pos 0 0) (pos 2 2) (pos 1 0) (pos 2 1) := by
  unfold MatchAt
  decide

example : ¬ MatchAt (i := grid) (true, false, false) (pos 0 0) (pos 2 2) (pos 1 0) (pos 2 1) := by
  unfold MatchAt
  decide

end MetaMathlibExt.Complexity.NPComplete.ChainedBlock
