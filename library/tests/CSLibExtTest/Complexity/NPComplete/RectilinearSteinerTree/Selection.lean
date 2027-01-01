/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Selection

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board Patch

-- Distinct compulsory sites are needed at the two ends of a relay.
example {b : Board} {v : Finset (ℤ × ℤ)} (sub : b.terminals ⊆ v)
    (j : Joined v) {d : Loc} (hd : d ∈ b.cells) :
    ∃ x ∈ v \ b.terminals, ∃ y ∈ v \ b.terminals, x ≠ y := by
  obtain ⟨x, hx, h⟩ := needs sub j hd .upper
  obtain ⟨y, hy, h'⟩ := needs sub j hd .relay
  refine ⟨x, hx, y, hy, ?_⟩
  rintro rfl
  simpa using h.unique h'
