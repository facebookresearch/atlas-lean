/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface4

/-!
# A wire neighbor of a three-way corner cannot be another corner
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

open Switch Lanes

example {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable} (h : Weave g c) :
    let p := (Cable.bundles 0 c).paths g
    ∀ u : p.Vertex, p.OpenAt u → u.2.val < (p.mid u.1).length →
      ∀ x y z w a b, p.incident (Medial.advance g) u x = [y, z, w] →
        p.incident (Medial.advance g) u y ≠ [x, a, b] := by
  intro p u hu hi x y z w a b hx hy
  have hlen := (h.corners 0 u hu hi x y z w hx).2
  rw [hy] at hlen
  contradiction
