/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.MinimalFrames

/-! # Minimality and recurrence for the zero frame -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (U : Set M3) (hu : U ∈ nhds 0) :
    ∃ (t : ℝ) (γ : M3), 100 ≤ t ∧ Change γ ∧ shear t * 0 * γ ∈ U := by
  have h : Stable Flow {0} := by
    refine ⟨isClosed_singleton, ?_, ?_⟩
    · rintro h _ _ rfl
      simp
    · rintro _ γ rfl _
      simp
  have hr : Represented {0} := ⟨{0}, isCompact_singleton, fun g hg =>
    ⟨1, change_one, by simpa using hg⟩⟩
  obtain ⟨S, hs, hm⟩ := minimal_frames h (Set.singleton_nonempty 0) hr
  obtain ⟨x, hx⟩ := hm.nonempty
  have he : x = 0 := hs hx
  exact shear_return hm (hr.subset hs) (he ▸ hx) hu 100

end MathlibExt.Dynamics.IndefiniteValues
