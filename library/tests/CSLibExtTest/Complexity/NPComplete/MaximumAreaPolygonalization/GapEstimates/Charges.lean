/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Charges

/-!
# The three charge estimates for specific port configurations
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates

example (i : Bool) :
    let a : Mark := ⟨(1, 0), ⟨0, (1, 0), (0, 0), 1⟩⟩
    let c : Mark := ⟨(1, 0), ⟨1, (0, 1), (0, 1), -1⟩⟩
    |charge 1000 a c i - scale 1000 ^ 740| ≤ scale 1000 ^ 735 := by
  intro a c
  have h := (estimates 1000 (by decide)).same a c (by unfold Small Box; decide)
    (by unfold Small Box; decide) (by decide) rfl i
  rwa [show det a.p.ray (c.p.offset - a.p.offset) = 1 by decide, mul_one] at h

example (i : Bool) :
    let a : Mark := ⟨(0, 0), ⟨0, (1, 1000 ^ 40 + 1), (0, 0), -1⟩⟩
    let c : Mark := ⟨(0, 1), ⟨0, (0, 0), (0, 0), 1⟩⟩
    |charge 1000 a c i - (-1) * scale 1000 ^ 780| ≤ scale 1000 ^ 775 := by
  intro a c
  exact (estimates 1000 (by decide)).aligned a c (by unfold Small Box; decide)
    (by unfold Small Box; decide) (by decide) (by decide) i

example (i : Bool) :
    let a : Mark := ⟨(1, 0), ⟨0, (1, 0), (0, 0), 1⟩⟩
    let c : Mark := ⟨(0, 0), ⟨0, (0, 0), (0, 0), -1⟩⟩
    scale 1000 ^ 799 ≤ |charge 1000 a c i| := by
  intro a c
  exact (estimates 1000 (by decide)).missed a c (by unfold Small Box; decide)
    (by unfold Small Box; decide) (by decide) (by decide) i

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.GapEstimates
