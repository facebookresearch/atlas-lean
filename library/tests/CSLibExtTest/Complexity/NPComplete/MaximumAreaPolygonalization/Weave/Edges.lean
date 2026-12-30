/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Edges

/-!
# A wire through a switch and the segment removed at the cut
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Switch Wires

variable {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable}

example (h : Weave g c) (v : Z) (e : E) :
    let d := Cable.bundles v c
    ((d.rail e 5).reverse ++ d.aroundSwitch e ++ d.rail (g.s e) 0).IsChain
      (Ink (chart c) v) := by
  intro d
  have hw := h.word_chain v (.incoming, e)
  rw [Bundles.incoming_word _ _ _ (h.privateDisk e)] at hw
  exact hw.tail.left_of_append

example (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ u : p.Vertex, p.OpenAt u → Ink (chart c) v (p.atVertex (p.advance u)) (p.atVertex u) := by
  intro p u hu
  exact (h.directed_ink v u hu u (p.advance u)
    (Or.inl ⟨(p.wiring u hu).cutEnd, rfl⟩)).symm

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
