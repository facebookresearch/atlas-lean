/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.SupportLayers

namespace MathlibExt.Geometry.Steinhaus

example : ∃ S : Set ℂ, ∀ v : ℂ, ∃! x, x ∈ S ∧ x ∈ lattice v 1 := by
  obtain ⟨S, hs, hh⟩ := separated_transversal
  refine ⟨S, fun v => ?_⟩
  obtain ⟨x, hx, hl⟩ := hh v 1 (by simp)
  refine ⟨x, ⟨hx, hl⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨k, hk⟩ := lattice_distance (n := 1) (by simp) hy' hl
  exact hs y hy x hx k hk

end MathlibExt.Geometry.Steinhaus
