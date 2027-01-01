/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Tail

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The output at the cut is reached, but the last tile is not a port. -/
example {w : List (ℕ × ℕ)} (h : Route (board 1 [[0, 1, 2]]) w) :
    vert 16 8 ∈ usedEdges (board 1 [[0, 1, 2]]) w ∧
      (tile (board 1 [[0, 1, 2]]) w (target (board 1 [[0, 1, 2]]))).1 > 16 := by
  obtain ⟨y, hy, he⟩ := ends_on_tail (by decide) (by decide) h
  rw [he]
  exact ⟨forced_vertical (p := (0, 0)) (y := 0) (by decide) h (Or.inl rfl) (by decide)
    (by decide), by dsimp; omega⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
