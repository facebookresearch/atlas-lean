/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Coarse

/-!
# Coarse images of a collinear triple and a clockwise triangle
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates

example : tri (coarse 1000 (0, 0)) (coarse 1000 (0, 1)) (coarse 1000 (0, 2)) ≠ 0 :=
  (coarse_turn (b := 1000) (x := (0, 0)) (y := (0, 1)) (z := (0, 2))
    (by decide) (by unfold Box; decide) (by unfold Box; decide) (by unfold Box; decide)
    (by decide) (by decide) (by decide)).1

example : tri (coarse 1000 (0, 0)) (coarse 1000 (0, 1)) (coarse 1000 (1, 0)) < 0 := by
  have h := (coarse_turn (b := 1000) (x := (0, 0)) (y := (0, 1)) (z := (1, 0))
    (by decide) (by unfold Box; decide) (by unfold Box; decide) (by unfold Box; decide)
    (by decide) (by decide) (by decide)).2
      (by decide)
  rw [show tri (0, 0) (0, 1) (1, 0) = -1 by decide, neg_one_mul] at h
  exact neg_pos.mp h

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates
