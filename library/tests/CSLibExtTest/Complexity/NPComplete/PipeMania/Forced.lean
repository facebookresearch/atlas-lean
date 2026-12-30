/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Forced

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- The first pitch on every output leg must be reached. -/
example {q : ℕ} {c : List (List ℕ)} {w : List (ℕ × ℕ)} (p : Switch.Port c)
    (hq : q ≤ c.length) (h : Route (board q c) w) :
    ∃ j < pitch c.length, vert (16 + j) (startCol c p) ∈ usedEdges (board q c) w :=
  meets_pitch (p := p) hq h (Or.inl rfl) le_rfl (by have := (altitude_bounds p).1; omega)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
