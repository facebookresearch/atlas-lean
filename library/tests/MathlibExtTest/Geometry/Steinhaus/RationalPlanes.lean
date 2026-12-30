/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.RationalPlanes

namespace MathlibExt.Geometry.Steinhaus

example (v u : ℂ) (hu : u ≠ 0) : planeSupport v u = support v ∪ support (v + u) := by
  apply planeSupport_pair
  · exact ⟨0, zero_mem _, by simp⟩
  · exact ⟨1, one_mem _, by simp⟩
  · simpa using hu

example (v u : ℂ) (hu : u * starRingEnd ℂ u = 1) :
    ∃ z, support (v + u * grid z) = planeSupport v u := by
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨z, hz, _⟩ := grid_choice (S := ∅) (v := v) (n := 1) (by simp [Separated])
    h0 (by simpa using hu) rfl (by simp) (by simp)
  exact ⟨z, hz⟩

end MathlibExt.Geometry.Steinhaus
