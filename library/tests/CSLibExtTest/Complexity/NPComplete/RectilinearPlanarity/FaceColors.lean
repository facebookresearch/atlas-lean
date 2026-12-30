/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceColors

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) (l : List Step) (hl : l ∈ F)
    (ho : rotation l = -4) (r : List Step) (hr : r ∈ F) (hi : rotation r = 4) :
    ∃ l ∈ F, ∃ r ∈ F, ∃ a ∈ l, ∃ b ∈ r,
      b.edge = a.edge.rev ∧ rotation l ≠ rotation r := by
  by_contra! hn
  obtain ⟨k, hk⟩ := h.dual_connected (fun w => decide (rotation w = 4)) (by
    intro p hp q hq a ha b hb he
    rw [hn p hp q hq a ha b hb he])
  have he := (hk l hl).trans (hk r hr).symm
  simp [ho, hi] at he

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
