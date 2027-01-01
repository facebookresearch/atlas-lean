/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshEdges

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {m : Mesh} {q : Link → ℤ} (b : m.Balanced q)
    {e : Link} (he : e ∈ m.links) {a : Dart} (ha : a ∈ (route q e).chain) :
    a.rev ∈ darts (m.faces q) := by
  rw [← b.paired]
  exact Multiset.mem_map.mpr ⟨a, b.segment he ha, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
