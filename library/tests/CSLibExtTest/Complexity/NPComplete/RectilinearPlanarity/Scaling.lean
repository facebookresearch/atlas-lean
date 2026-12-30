/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Scaling

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : (1, 0) ∈ Tube ∅ {(0, 0), (1, 0)} := by
  refine ⟨(0, 0), by unfold Near; decide, .inr ⟨by simp, by simp [triple], ?_⟩⟩
  simp

example : (0, 1) ∉ Tube ∅ {(0, 0), (1, 0)} := by
  rintro ⟨x, hx, ha⟩
  rw [hx.unique (y := (0, 0)) (by unfold Near; decide)] at ha
  simp at ha

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
