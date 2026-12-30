/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Edges

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

/-- A horizontal adjacency only one row above the ports is impossible. -/
example {q x : ℕ} {c : List (List ℕ)} (h : IsFree (board q c) (17, x)) :
    ¬IsFree (board q c) (17, x + 1) := by
  intro h'
  obtain ⟨p, e, _⟩ := horizontal_edge (by decide) h h'
  have := high_wire p
  omega

/-- In the switch box, the column adjacent to a leg has no vertical adjacency. -/
example {q : ℕ} {c : List (List ℕ)} (h : IsFree (board q c) (4, 5)) :
    ¬IsFree (board q c) (5, 5) := by
  intro h'
  have := low_vertical (by decide) h h'
  omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
