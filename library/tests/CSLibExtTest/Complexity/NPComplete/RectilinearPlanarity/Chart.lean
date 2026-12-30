/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Chart

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def points (i : ℕ) := (i, 0)

example : Compatible points 0 1 1 2 := by
  rw [compatible_iff]
  intro _ _ _ _
  exact ⟨rfl, .inr (.inr (.inl rfl))⟩

example : ¬Compatible points 0 2 1 3 := by
  intro h
  obtain ⟨_, ha, hb, _⟩ := h (by simp) (1, 0)
    (by simp [points, Set.uIcc, Prod.le_def])
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
