/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ClosedSubgroupNonDyadic.FiniteQuotients

/-! # Tests for interpolation by finite group homomorphisms -/

open Set Cardinal TopologicalSpace ClosedSubgroupNonDyadic

/-- A single finite group suffices for a sequence of pairwise distinct homomorphisms. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    (hw : ∀ B : Set (Set G), IsTopologicalBasis B → ℵ₀ < #B) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F), Finite F ∧ DiscreteTopology F ∧
      ∃ π : ℕ → G →ₜ* F, Function.Injective π := by
  obtain ⟨F, g, t, hf, hd, D, hD, π, hπ⟩ := finite_interpolation (I := ℕ) le_rfl mk_le_aleph0 hw
  refine ⟨F, g, t, hf, hd, π, fun i j h => ?_⟩
  by_contra hne
  obtain ⟨d, hne'⟩ := exists_ne (1 : D)
  obtain ⟨x, hx⟩ := hπ fun k => if i = k then d else 1
  have he := hx i
  rw [h, hx j, ite_eq_right hne, ite_eq_left rfl] at he
  exact hne' (Subtype.ext he.symm)
