/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlanarSites

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def row : Plot ℕ where
  atSite n := (n, 0)
  mark z := s(z.1.toNat, z.1.toNat)

example : row.Line 1 0 2 := by
  have h : row.Line 0 1 0 := by
    refine ⟨rfl, rfl, by simp [row, Goes], fun z hz => ?_⟩
    simp [row, Between, Goes] at hz
    omega
  exact h.rev

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
