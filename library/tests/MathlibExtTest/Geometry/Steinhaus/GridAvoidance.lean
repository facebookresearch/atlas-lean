/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.GridAvoidance

namespace MathlibExt.Geometry.Steinhaus

example {y : ℂ} (hy : y ∉ rationalGrid) :
    Filter.Eventually (fun z =>
      (grid z - y) * starRingEnd ℂ (grid z - y) ∉ rationalGrid) gridFilter := by
  have hn : y ∉ plane 0 1 := by simpa [plane]
  simpa using avoid_center one_ne_zero (by simp) hn

example {S : Set ℂ} (h : Separated S) : (S ∩ lattice 0 1).Subsingleton := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  obtain ⟨k, hk⟩ := lattice_distance (n := 1) (by simp) hx' hy'
  exact h x hx y hy k hk

end MathlibExt.Geometry.Steinhaus
