/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Networks

namespace MathlibExt.Geometry.SteinerRatio

example (x y : Plane) : mstLength {x, y} ≤ linkCost [(x, y), (y, x), (x, x)] := by
  refine mst_le_links (by simp) ?_ ?_
  · intro P h a ha b hb
    have he := h (x, y) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  · simp [Internal]

example (x y p q : Plane) (hp : Wbtw ℝ x p y) (hq : Wbtw ℝ x q y) :
    ∃ fs, linkCost fs = linkCost [(x, y)] ∧
      ∀ Q, Stable fs Q → Stable [(x, y)] Q ∧ ∀ z ∈ [p, q], Q z ↔ Q x := by
  refine refine_links [p, q] ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨⟨(x, y), by simp, hp⟩, ⟨(x, y), by simp, hq⟩⟩
  · simp

end MathlibExt.Geometry.SteinerRatio
