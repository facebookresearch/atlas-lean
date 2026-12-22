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

-- An empty grid requires no blocks, but even here the enumeration must contain zero.
example : verify ([], bitEncode ((0, [0], []) : Certificate)) = true := by
  classical
  rw [verify, decide_eq_true_iff]
  have h : Ready ([], (0, [0], [])) := by simp [Ready, cols, rows]
  refine ⟨[], _, rfl, bitDecode_bitEncode _, h, ?_⟩
  simp [Rules, Flood, Cell, puzzle]

-- The board may not hide cells by supplying an incomplete enumeration.
example : ¬ Ready ([[(false, 0), (true, 0)]], (2, [0], [])) := by
  simp [Ready, cols, rows]

-- No certificate can make a truncated frame into a valid grid.
example (w : List Bool) : verify ([true], w) = false := by
  have hx : bitDecode (α := ChainedBlockInstance) [true] = none := rfl
  simp [verify, Valid, hx]

-- An injective but gapped numbering does not certify the stated cardinality.
example : ¬ Numbered id ({0, 2} : Set ℕ) 3 := by
  intro h
  have := (h.2.1 0 (by simp)).2
  simp at this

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
