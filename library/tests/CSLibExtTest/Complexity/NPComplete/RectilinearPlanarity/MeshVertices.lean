/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshVertices

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (m : Mesh) (q : Link → ℤ) : node (m.w, m.h) ∈ m.vertices q := by
  simp [Mesh.node_mem, Mesh.points]

example (m : Mesh) : joint (east 0 0) false ∉ m.vertices (fun _ => 0) := by
  simp [Mesh.mem_vertices, route, Course.bends]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
