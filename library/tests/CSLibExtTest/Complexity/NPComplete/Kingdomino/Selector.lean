/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Selector

open MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- The diagonally separated positions `(0, -1)` and `(1, 0)` are not adjacent. -/
example : ¬boardGraph.Adj (0, -1) (1, 0) := by
  intro h
  have h' := Selector.step h
  dsimp at h'
  omega

/-- The two projections can combine coordinates from different cells. -/
example : ((-1, 3) : ℤ × ℤ) ∈ Selector.box {(-1, 2), (0, 3)} := by
  simp [Selector.box]
