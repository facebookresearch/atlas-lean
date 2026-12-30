/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.SmallOrbits

/-!
# Strict shrinkage of orbits larger than the uniform bound
-/

open DistinguishingSet MulAction
open scoped Pointwise

example (h : PrimitiveBound) {C : (G : Type) → [Group G] → Prop} (hC : HasWitnesses C) :
    ∃ D : ℕ, ∀ (Y : Type) [Finite Y] (P : Subgroup (Equiv.Perm Y)), C P →
      ∃ B : Set Y, ∀ y : Y, D < Nat.card (orbit P y) →
        orbit (stabilizer P B) y ⊂ orbit P y := by
  obtain ⟨D, hD⟩ := small_orbits h hC
  refine ⟨D, ?_⟩
  intro Y _ P hp
  obtain ⟨B, hb⟩ := hD Y P hp
  refine ⟨B, fun y hy => ⟨orbit_subgroup_subset _ _, ?_⟩⟩
  intro hsub
  have hle := hb y
  rw [Nat.card_coe_set_eq] at hy hle
  exact hy.not_ge ((Set.ncard_le_ncard hsub).trans hle)
