/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ClosedSubgroupNonDyadic.CircleQuotients

/-! # Tests for circle interpolation -/

open Set Cardinal TopologicalSpace ClosedSubgroupNonDyadic

/-- The same two circle values can be prescribed along every subset of the natural numbers. -/
example {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hw : ∀ B : Set (Set G), IsTopologicalBasis B → ℵ₀ < #B) :
    ∃ (z : Circle) (π : ℕ → G →ₜ* Circle), z ≠ 1 ∧
      ∀ s : Set ℕ, ∃ x, ∀ i, π i x = z ↔ i ∈ s := by
  classical
  obtain ⟨D, hD, π, hπ⟩ := circle_interpolation (I := ℕ) le_rfl mk_le_aleph0 hw mul_comm
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  have hz : d.val ≠ 1 := fun h => hd (Subtype.ext h)
  refine ⟨d, π, hz, fun s => ?_⟩
  obtain ⟨x, hx⟩ := hπ fun i => if i ∈ s then d else 1
  refine ⟨x, fun i => ?_⟩
  rw [hx i]
  by_cases hi : i ∈ s <;> simp [hi, hz.symm]
