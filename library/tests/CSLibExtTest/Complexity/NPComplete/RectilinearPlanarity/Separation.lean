/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Separation

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (p : Placement) (e : Link) {q : Link → ℤ} (h : q e = 0) (z) :
    z ∈ Mesh.core p q e ↔ Between (p (node e.1)) (p (node (tip e))) z (route q e).i := by
  simp [Mesh.core, Course.chain, Course.walk, Course.bends, route, h]

example {m : Mesh} {q : Link → ℤ} {p : Placement} (b : m.Balanced q)
    (g : Grid (m.vertices q) (darts (m.faces q)) p) :
    Disjoint (Mesh.reserve p q (east 0 0)) (Mesh.reserve p q (north 0 0)) :=
  b.separate g (Mesh.mem_east.mpr ⟨m.wide, Nat.zero_le _⟩)
    (Mesh.mem_north.mpr ⟨Nat.zero_le _, m.high⟩) (by simp [east, north])

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
