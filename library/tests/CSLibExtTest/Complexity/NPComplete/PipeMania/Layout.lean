/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Layout

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- One triple gives two long cut legs and three uncut wires of width four. -/
example : target (board 1 [[0, 1, 2]]) = 5840 := by
  rw [target_board]
  decide

/-- A two-switch board has the source above the second switch, not the cut output. -/
example : source (board 1 [[0, 1, 2], [0, 1, 2]]) = (3661, 44) := by
  rw [source_board (by decide)]
  decide

/-- The short horizontal gap is on the ring, but the middle of the U is blocked. -/
example : onRing (0, 0) (16, 9) = true ∧ onRing (0, 0) (16, 6) = false := by decide

/-- The full board, not just the port wiring, is generated in polynomial time. -/
example : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun i : ℕ × List (List ℕ) => board i.1 i.2) := polyRaw_board

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
