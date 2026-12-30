/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusGroupMaximalClosedCircleAMR10Problem0401

open MathlibExt.GroupTheory.MobiusGroupMaximalClosedCircleAMR10Problem0401Wanted

/-- The normalized formula includes the identity. -/
example : IsMobius (Homeomorph.refl Circle) := by
  exact ⟨1, 0, by simp, fun z => by simp⟩

/-- Orientation does not require the lift to be normalized at zero. -/
example : IsOrientationPreserving (Homeomorph.refl Circle) := by
  exact ⟨fun t => t + 2 * Real.pi, fun _ _ h => by linarith,
    fun t => (Circle.exp_add_two_pi t).symm⟩

/-- A single non-Möbius element rules out the first alternative for a closed overgroup. -/
example (G : Subgroup (Circle ≃ₜ Circle)) (hp : ∀ g ∈ G, IsOrientationPreserving g)
    (hc : IsUniformlyClosed G) (hm : ∀ g, IsMobius g → g ∈ G)
    (f : Circle ≃ₜ Circle) (hf : f ∈ G) (hne : ¬IsMobius f) (p : Circle ≃ₜ Circle) :
    p ∈ G ↔ IsOrientationPreserving p := by
  refine ⟨hp p, ?_⟩
  exact ((mobiusMaximalClosed_holds G hp hc hm).resolve_left (fun h => hne (h f hf))) p
