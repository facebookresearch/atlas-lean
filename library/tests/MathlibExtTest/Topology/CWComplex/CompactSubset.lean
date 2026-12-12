/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CWComplex.CompactSubset

/-!
# Tests for compact subsets of CW complexes
-/

@[expose] public section

open Set Topology

namespace MathlibExtTest.Topology.CWComplex.CompactSubset

variable {X : Type*} [TopologicalSpace X] [T2Space X]

-- Closure-finiteness: a closed cell of an absolute CW complex meets only finitely many cells.
example {C : Set X} [CWComplex C] (n : ℕ) (i : RelCWComplex.cell C n) :
    {c : Σ m, RelCWComplex.cell C m |
      (RelCWComplex.closedCell n i ∩ RelCWComplex.openCell c.1 c.2).Nonempty}.Finite :=
  RelCWComplex.finite_setOf_inter_openCell_nonempty RelCWComplex.isCompact_closedCell

-- Hatcher's Proposition A.1 for an absolute CW complex.
example {C K : Set X} [CWComplex C] (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : CWComplex.Subcomplex C, RelCWComplex.Finite (E : Set X) ∧ K ⊆ E :=
  RelCWComplex.exists_finite_subcomplex_superset hK hKC

-- The relative form: the subcomplex contains the base, and finitely many cells besides.
example {C D K : Set X} [RelCWComplex C D] (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : RelCWComplex.Subcomplex C, RelCWComplex.Finite (E : Set X) ∧ D ⊆ E ∧ K ⊆ E := by
  obtain ⟨E, hE, hKE⟩ := RelCWComplex.exists_finite_subcomplex_superset hK hKC
  exact ⟨E, hE, E.base_subset, hKE⟩

-- In a discrete space, whose points are the zero-cells, a compact set meets finitely many cells.
example {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {K : Set Y} (hK : IsCompact K) :
    {c : Σ m, RelCWComplex.cell (univ : Set Y) m |
      (K ∩ RelCWComplex.openCell c.1 c.2).Nonempty}.Finite :=
  RelCWComplex.finite_setOf_inter_openCell_nonempty hK

end MathlibExtTest.Topology.CWComplex.CompactSubset
