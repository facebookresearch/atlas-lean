/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshBalance

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {m : Mesh} :
    ∀ _g : Tracks m (fun _ => 0), m.Balanced (fun _ => 0) := by
  intro g
  exact g.balanced (by simp) (by simp) (by simp) (by simp [curl])

example : ∑ x ∈ Finset.range 2, ∑ y ∈ Finset.range 2,
    curl (fun e => if e = north 1 0 then 2 else 0) x y = 0 := by
  apply Mesh.curl_sum (m := ⟨2, 2, by decide, by decide⟩)
  · simp [north, east]
  · simp [north]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
