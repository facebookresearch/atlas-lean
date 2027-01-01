/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.RingNeighbors

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- A tile directly to the right of the first input is an obstacle, not a fourth side. -/
example {q : ℕ} (h : IsFree (board q [[0, 1, 2]]) (16, 5)) : False := by
  have hn := input_neighbors (c := [[0, 1, 2]]) (0, 0) h ⟨1, by decide, by unfold Toward; decide⟩
  simp [input, column, Switch.address] at hn

/-- The top row of the outer return extends beyond the outermost terminal on either side. -/
example : IsFree (board 1 [[0, 1, 2]]) (16, 1) ∧ IsFree (board 1 [[0, 1, 2]]) (16, 35) :=
  ⟨gap_free (c := [[0, 1, 2]]) (j := 3) (0, 0) true (by decide),
    gap_free (c := [[0, 1, 2]]) (j := 73) (0, 0) true (by decide)⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
