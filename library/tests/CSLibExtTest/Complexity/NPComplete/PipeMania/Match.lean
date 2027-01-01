/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Match

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- An input cannot take both ways around a switch. -/
example {q : ℕ} {c : List (List ℕ)} {w : List (ℕ × ℕ)} (p : Switch.Port c)
    (hq : q ≤ c.length) (h : Route (board q c) w)
    (h₁ : gapEdge c p true 0 ∈ usedEdges (board q c) w) :
    gapEdge c p false 0 ∉ usedEdges (board q c) w := by
  obtain ⟨s, hs⟩ := matching hq h
  have a := (hs p true 0 (by unfold gapLength; split_ifs <;> decide)).mp h₁
  rw [hs p false 0 (by change 0 < 28; decide), ← a]
  decide

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
