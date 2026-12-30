/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Grow

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- If `Seed B (fun _ => 0) 0 0`, `Fits B`, and `Sealed B` hold, there exists a play of
`chain 0 0` from `B` to a board on which `wire 0 0 401` is absent. -/
example (B : List PlacedCell) (s : Seed B (fun _ => 0) 0 0) (g : Fits B) (h : Sealed B) :
    ∃ C, Plays B (chain 0 0) C ∧ Absent C (wire 0 0 401) := by
  obtain ⟨C, p, _, out, _⟩ := layChain s g h
  exact ⟨C, p, out.1 rfl⟩
