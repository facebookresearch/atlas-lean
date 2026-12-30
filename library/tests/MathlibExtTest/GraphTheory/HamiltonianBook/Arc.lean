/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Arc

namespace MetaMathlibExt.FiveColor.HamiltonianBook

-- At a vertex away from an edge, the count of that edge is unchanged on a short
-- initial segment, even when the destination is one of its endpoints.
example {V : Type} {G : SimpleGraph V} {D : Drawing G} {a b c : V}
    (hab : G.Adj a b) (hca : G.Adj c a) (hne : c ≠ b) {t : ℝ} (ht : Near D c a t) :
    rayEdge D a b t (D.height c a t) = rayEdge D a b (D.x c) (D.y c) := by
  have h : Arc D {a, b} a b (rayEdge D a b) := .edge (by simp) (by simp) hab
  exact h.at_near hca (by simp [hca.ne, hne]) ht

end MetaMathlibExt.FiveColor.HamiltonianBook
