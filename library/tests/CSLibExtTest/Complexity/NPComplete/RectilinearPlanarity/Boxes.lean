/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Boxes

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (e : Link) : (pieces e 0).length = 1 ∧ (pieces e 1).length = 12 ∧
    (pieces e 2).length = 12 := by exact ⟨rfl, rfl, rfl⟩

example : ¬LinkMark (east 0 0) s(post (north 0 0) 2, post (north 0 0) 2) := by
  intro h
  have hh := h.unique (LinkMark.localPair (e := north 0 0) 2 2)
  simp [east, north] at hh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
