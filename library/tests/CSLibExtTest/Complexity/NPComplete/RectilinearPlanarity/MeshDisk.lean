/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshDisk

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (m : Mesh) :
    ∃ p, Grid (m.vertices (fun _ => 0)) (darts (m.faces (fun _ => 0))) p :=
  Mesh.Balanced.draw ⟨by simp, by simp, by simp, by simp [curl]⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
