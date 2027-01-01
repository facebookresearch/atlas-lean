/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshTracks

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Fan 1 3 2 0 := by unfold Fan; decide

example : ¬Fan 0 0 1 2 := by unfold Fan; decide

example {q : Link → ℤ} (g : Tracks ⟨2, 2, by decide, by decide⟩ q) :
    Fan (g.first (east 1 1)) (g.first (north 1 1))
      (g.last (east 0 1) + 2) (g.last (north 1 0) + 2) :=
  g.fan (by decide) (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
