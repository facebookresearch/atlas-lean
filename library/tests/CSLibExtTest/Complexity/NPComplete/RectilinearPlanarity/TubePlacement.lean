/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.TubePlacement

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (e : Link) :
    ∃ p, Patch e 2 (0, 0) (3, 0) (Tube Set.univ Set.univ) p := by
  exact Tube.hairpin (x := (0, 0)) (y := (1, 0)) (b := (0, 1)) (c := (1, 1))
    (i := 0) (j := 1) e (by simp [Goes]) (by simp [Goes]) (by simp [Goes])
    (by decide) (by decide) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
