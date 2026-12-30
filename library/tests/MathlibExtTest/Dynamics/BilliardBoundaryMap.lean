/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.BilliardBoundaryMap

/-!
# Tests for the billiard boundary map
-/

open Set Real BoundaryMap WantedExt.Dynamics.BilliardTablesAndFlows
open scoped InnerProductSpace

variable {B : Set Plane} (b : Frame B) (table : IsBilliardTable B)

/-- The middle angle is normal incidence, whereas angle zero grazes the boundary. -/
example (q : Plane) (hq : q ∈ frontier B \ singularPoints B) :
    regular b (q, b.basis q 1) ∧ ¬regular b (q, velocity b q 0) := by
  constructor
  · simpa [velocity] using (angle b q hq (π / 2) ⟨pi_div_two_pos, half_lt_self pi_pos⟩).1
  · intro h
    simpa [velocity, (b.basis q).inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide)] using h.2.2

/-- A first impact at a corner gives no value, not even a later regular return. -/
example (z : Plane × Plane) {t : ℝ} (ht : 0 < t)
    (hinside : ∀ s ∈ Ioo 0 t, z.1 + s • z.2 ∈ B)
    (hcorner : z.1 + t • z.2 ∈ singularPoints B) : collision b z = Part.none := by
  apply Part.eq_none_iff'.mpr
  rintro ⟨s, hs⟩
  have disj := Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr table.1)
  rcases lt_trichotomy s t with h | rfl | h
  · exact disj hs.2.2.2.1 (hinside s ⟨hs.2.1, h⟩)
  · exact hs.2.2.2.2 hcorner
  · exact disj hcorner.1 (hs.2.2.1 t ⟨ht, h⟩)

/-- On a smooth table the reflected state again has arclength and open-angle coordinates. -/
example (hc : Convex ℝ B) {L : ℝ} (a : Arclength b L) (hs : singularPoints B = ∅)
    (z : Plane × Plane) {t : ℝ} (ht : hit b z t) :
    ∃ s : AddCircle L, ∃ θ ∈ Ioo 0 π, (a.q s, velocity b (a.q s) θ) ∈ collision b z := by
  obtain ⟨hr, hval⟩ := reflected b table hc z t ht
  obtain ⟨⟨s, θ⟩, h, e⟩ := (cylinder b a hs).surjOn (show bounce b z t ∈ {y | regular b y} from hr)
  exact ⟨s, θ, h.2, (hval _).mpr e⟩
