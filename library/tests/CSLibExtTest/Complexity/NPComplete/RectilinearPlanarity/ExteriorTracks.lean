/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExteriorTracks

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Away 1 1 (2, 0) ∧ ¬Away 1 1 (2, 2) := by simp [Away]

example {m : Mesh} {q : Link → ℤ} (g : Tracks m q) {l : List Foot} {f : ℤ × ℤ → ZMod 2}
    (h : g.Confined l 1 1) (hf : Stable l f) :
    f (g.p (1, 0)) = f (g.p (0, 0)) :=
  h.exterior hf (by decide) (by decide) (by simpa [Mesh.points] using m.wide) (by simp [Away])

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
