/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Corners

/-!
# Neighbor order at opposite wire ends
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Switch Wires

variable {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable}

example (h : Weave g c) (v : Z) (e : E) :
    let p := (Cable.bundles v c).paths g
    let i : Contact E := (.main, e)
    let x := p.start i
    outward (p.first i) (p.second i) (p.second (.leaf, g.s.symm e))
      (p.atVertex (p.advance x)) := by
  intro p i x
  have ha := (h.incident_three v (p.advance x) x (p.advance x) (p.last i)
    (p.last (.leaf, g.s.symm e)) (by
      rw [Paths.incident, ite_eq_left (show x.2.val = 0 from rfl)]
      rfl)).1
  simpa only [x, p, Paths.last, Paths.start_coord, Paths.stop_coord, Equiv.apply_symm_apply] using ha

example (h : Weave g c) (v : Z) (u : ((Cable.bundles v c).paths g).Vertex) (i : Contact E) :
    let p := (Cable.bundles v c).paths g
    (p.incident (Medial.advance g) u (p.retreat (p.stop i))).length ≤ 2 := by
  intro p
  exact (h.incident_three v u (p.stop i) (p.retreat (p.stop i))
    (p.start (Medial.advance g (g.disk i))) (p.start (g.disk i))
    (by simp [p, Paths.incident, Paths.stop])).2

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
