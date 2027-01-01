/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshDrawing

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (m : Mesh) : ∃ p, m.Draws (fun _ => 0) p := by
  apply (Mesh.Padded.draws_iff ⟨by simp, by simp⟩).mpr
  exact ⟨fun _ => 0, ⟨by simp, by simp, by simp, by simp [curl]⟩, by simp⟩

example (e : Link) : OnLink e 1 (post e 7) ∧ ¬OnLink e 0 (post e 7) := by
  simp [OnLink, post]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
