/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.IntegerWinding
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- A regular crossing inside a box counts once with the identity orientation.
example : ∀ᶠ ρ in localized (0 : Coord 1),
    mass (-1) 1 ρ id (fun _ => 1) = 1 := by
  obtain ⟨s, hs, h⟩ := regular_mass (f := id) (a := (-1 : Coord 1)) (b := 1)
    (g := fun _ => 1) (y := 0) (fun _ _ => contDiffAt_id) (fun _ _ => continuousAt_const)
    (by
      intro x _ _ hx
      change x = 0 at hx
      subst x
      refine ⟨?_, zero_lt_one, by simp [ContinuousLinearMap.det]⟩
      exact pi_Icc_mem_nhds (fun _ => by simp) (fun _ => by simp))
  have he : s = {0} := by
    ext x
    rw [hs]
    simp only [id_eq, Finset.mem_singleton]
    exact ⟨fun h => h.2.2, by rintro rfl; exact ⟨⟨neg_nonpos.mpr zero_le_one,
      zero_le_one⟩, zero_lt_one, rfl⟩⟩
  simpa [he, jacSign, ContinuousLinearMap.det] using h

-- A weight concentrated near zero gives no contribution on an empty fiber.
example : ∀ᶠ ρ in localized (0 : Coord 2),
    mass 0 1 ρ (fun _ => 1) (fun _ => 1) = 0 := by
  obtain ⟨s, hs, h⟩ := regular_mass (f := fun _ => 1) (a := 0) (b := 1)
    (g := fun _ => 1) (y := (0 : Coord 2)) (fun _ _ => contDiffAt_const)
    (fun _ _ => continuousAt_const) (by simp)
  have he : s = ∅ := by ext x; simp [hs]
  simpa [he] using h
