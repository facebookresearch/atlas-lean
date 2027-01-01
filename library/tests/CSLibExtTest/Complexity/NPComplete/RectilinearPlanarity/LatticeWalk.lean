/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.LatticeWalk

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example :
    let l : List Foot := [⟨(0, 0), 3, 0⟩, ⟨(1, 0), 0, 1⟩, ⟨(1, 1), 1, 2⟩, ⟨(0, 1), 2, 3⟩]
    (l.map Foot.angle).sum ≠ 0 := by
  intro l
  have h : Follow l ((0, 0), 3) ((0, 0), 3) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hr := (h.polygon (by unfold l; decide) (by unfold l; decide)).1
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
