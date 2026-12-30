/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.ConnectedIrreducible

/-!
# Tests for connected group schemes over a field being irreducible
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.ConnectedIrreducible

open _root_.AlgebraicGeometry CategoryTheory

/-- A connected group scheme locally of finite type over a field is irreducible. -/
example {k : Type} [Field k] {G : Scheme.{0}} (f : G ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk f)] [LocallyOfFiniteType f] [ConnectedSpace G] : IrreducibleSpace G := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact irreducibleSpace_of_connectedSpace_of_grpObj f

/-- Pairwise disjoint, locally finite irreducible components are open. -/
example {X : Type*} [TopologicalSpace X] (hd : (irreducibleComponents X).PairwiseDisjoint id)
    (hf : LocallyFinite ((↑) : irreducibleComponents X → Set X)) {s : Set X}
    (hs : s ∈ irreducibleComponents X) : IsOpen s :=
  isOpen_of_mem_irreducibleComponents_of_locallyFinite hd hf s hs

/-- In a Noetherian space the irreducible components are finitely many, so they form a locally
finite family, and pairwise disjoint components are open. -/
example {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    (hd : (irreducibleComponents X).PairwiseDisjoint id) {s : Set X}
    (hs : s ∈ irreducibleComponents X) : IsOpen s := by
  have : Finite (irreducibleComponents X) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  exact isOpen_of_mem_irreducibleComponents_of_locallyFinite hd (locallyFinite_of_finite _) s hs

/-- Boundary case: an irreducible space has the single irreducible component `univ`, which the
lemma finds open. -/
example {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] : IsOpen (Set.univ : Set X) := by
  have hX : irreducibleComponents X = {Set.univ} := irreducibleComponents_eq_singleton
  have : Finite (irreducibleComponents X) := by
    rw [hX]
    exact Set.finite_singleton _ |>.to_subtype
  exact isOpen_of_mem_irreducibleComponents_of_locallyFinite
    (hX ▸ Set.pairwiseDisjoint_singleton _ _) (locallyFinite_of_finite _) _ (hX ▸ rfl)

end MathlibExtTest.AlgebraicGeometry.Group.ConnectedIrreducible
