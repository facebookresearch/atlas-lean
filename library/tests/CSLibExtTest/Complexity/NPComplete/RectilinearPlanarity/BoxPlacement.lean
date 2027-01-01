/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxPlacement

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {m : Mesh} {q : Link → ℤ} {p : Placement} (b : m.Balanced q)
    (g : Grid (m.vertices q) (darts (m.faces q)) p) :
    ∃ P, Patch (east 0 0) 0 (triple (p (node (0, 0)))) (triple (p (node (1, 0))))
      (Mesh.reserve p q (east 0 0)) P := by
  have h := b.patch g (Mesh.mem_east.mpr ⟨m.wide, Nat.zero_le _⟩)
  rw [(b.horizontal 0 m.wide).1] at h
  exact h

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
