/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.LocallyFinite
public import Mathlib.AlgebraicGeometry.Noetherian
import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity
import MathlibExt.AlgebraicGeometry.IrreducibleComponentsStalk

/-!
# Connected locally Noetherian group schemes over a field are irreducible

* `AlgebraicGeometry.irreducibleSpace_of_connectedSpace_of_grpObj`: a connected, locally
  Noetherian group scheme over a field is irreducible.
* `isOpen_of_mem_irreducibleComponents_of_locallyFinite`: in a topological space whose irreducible
  components are pairwise disjoint and form a locally finite family, every irreducible component
  is open.

Every point of a group scheme `G` over a field lies on exactly one irreducible component
(`existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit` with
`Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff`), so distinct components are
disjoint. If `G` is locally Noetherian, every point has an affine open neighbourhood `U` that is a
Noetherian space. Then `U` has finitely many irreducible components, and a component `Z` of `G`
meeting `U` meets it in a component of `U` whose closure is `Z`, so only finitely many components
of `G` meet `U`. The complement
of a component is the union of the other components, a locally finite family of closed sets, so
it is closed. Each component is therefore open and closed, and the connected scheme `G` is the
component of any of its points.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.10 (Tag 0B7Q): "Let G be a group
scheme over a field k. If G is connected, then G is irreducible." This module proves the case
where `G` is locally Noetherian, which includes every `G` locally of finite type over `k`
(`LocallyOfFiniteType.isLocallyNoetherian`), by a route that differs from Stacks': Stacks
reduces to an algebraically closed field and a Jacobson scheme whose closed points are rational,
and translates the component through the identity; here the proof uses local Noetherianity and
the local finiteness of the components. The disjointness of distinct components is the step "Then
Z ∩ Z′ = ∅" of Stacks' proof (by Lemma 39.7.4, Tag 047M). The local finiteness of the components,
and the openness of pairwise disjoint, locally finite components: No source cited here states this
step.
-/

@[expose] public section

open CategoryTheory

universe u

/-- **Disjoint, locally finite irreducible components are open.** Let `X` be a topological space
whose irreducible components are pairwise disjoint and form a locally finite family. Then every
irreducible component of `X` is open. -/
theorem isOpen_of_mem_irreducibleComponents_of_locallyFinite {X : Type*} [TopologicalSpace X]
    (hd : (irreducibleComponents X).PairwiseDisjoint id)
    (hf : LocallyFinite ((↑) : irreducibleComponents X → Set X))
    (s : Set X) (hs : s ∈ irreducibleComponents X) : IsOpen s := by
  let g : {Z : irreducibleComponents X // Z.1 ≠ s} → irreducibleComponents X := Subtype.val
  have hcl : IsClosed (⋃ Z : {Z : irreducibleComponents X // Z.1 ≠ s}, (Z.1 : Set X)) :=
    (hf.comp_injective (g := g) Subtype.val_injective).isClosed_iUnion
      fun Z => isClosed_of_mem_irreducibleComponents _ Z.1.2
  have heq : (⋃ Z : {Z : irreducibleComponents X // Z.1 ≠ s}, (Z.1 : Set X)) = sᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨Z, hxZ⟩ hxs
      exact Z.2 (hd.elim Z.1.2 hs (Set.not_disjoint_iff.2 ⟨x, hxZ, hxs⟩))
    · intro hxs
      refine ⟨⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
        fun h => hxs (h ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
  exact isClosed_compl_iff.1 (heq ▸ hcl)

namespace AlgebraicGeometry

-- The irreducible components of a locally Noetherian scheme form a locally finite family: a
-- component `Z` meeting a Noetherian affine open `U` meets it in an irreducible component of `U`,
-- whose closure is `Z`, and `U` has only finitely many components.
private theorem locallyFinite_irreducibleComponents_of_pairwiseDisjoint {X : Scheme.{u}}
    [IsLocallyNoetherian X] :
    LocallyFinite ((↑) : irreducibleComponents X → Set X) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : TopologicalSpace.NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := U)
  refine ⟨U, U.isOpen.mem_nhds hxU, ?_⟩
  have hcl : ∀ Z : irreducibleComponents X, ((Z : Set X) ∩ U).Nonempty →
      (Z : Set X) = closure (Subtype.val '' (Subtype.val ⁻¹' (Z : Set X) : Set U)) := by
    intro Z hZ
    have himg : Subtype.val '' (Subtype.val ⁻¹' (Z : Set X) : Set U) = (Z : Set X) ∩ U := by
      ext y
      constructor
      · rintro ⟨⟨y, hy⟩, hyZ, rfl⟩; exact ⟨hyZ, hy⟩
      · rintro ⟨hyZ, hy⟩; exact ⟨⟨y, hy⟩, hyZ, rfl⟩
    rw [himg]
    apply le_antisymm
    · exact subset_closure_inter_of_isPreirreducible_of_isOpen Z.2.1.2 U.isOpen hZ
    · exact closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents _ Z.2)
  refine Set.Finite.of_finite_image
    (f := fun Z : irreducibleComponents X => (Subtype.val ⁻¹' (Z : Set X) : Set U))
    (hfin.subset ?_) ?_
  · rintro _ ⟨Z, hZ, rfl⟩
    refine preimage_mem_irreducibleComponents Z.2 U.isOpen.isOpenEmbedding_subtypeVal ?_
    obtain ⟨y, hyZ, hyU⟩ := hZ
    exact ⟨y, hyZ, ⟨y, hyU⟩, rfl⟩
  · intro Z₁ h₁ Z₂ h₂ h
    apply Subtype.ext
    rw [hcl Z₁ h₁, hcl Z₂ h₂]
    simp only at h
    rw [h]

-- Every point of a group scheme over a field lies on exactly one irreducible component: the
-- components through a point correspond to the minimal primes of its local ring, which is unique.
private theorem existsUnique_mem_irreducibleComponents_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] :
    ∀ g : G, ∃! Z : Set G, Z ∈ irreducibleComponents G ∧ g ∈ Z := fun g =>
  (Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff G g).2.2
    ((existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit f).1 g)

-- Distinct irreducible components of a group scheme over a field are disjoint.
private theorem pairwiseDisjoint_irreducibleComponents_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] :
    (irreducibleComponents G).PairwiseDisjoint id := by
  intro Z hZ Z' hZ' hne
  refine Set.disjoint_left.2 fun g hgZ hgZ' => hne ?_
  exact (existsUnique_mem_irreducibleComponents_of_grpObj f g).unique ⟨hZ, hgZ⟩ ⟨hZ', hgZ'⟩

/-- **Connected group schemes are irreducible.** Let `G` be a locally Noetherian group scheme over
a field `k`. If `G` is connected, then `G` is irreducible. This is the case of the Stacks project,
Groupoid Schemes, Lemma 39.7.10 (Tag 0B7Q), where `G` is locally Noetherian; it includes the case
where the structure morphism `f` is locally of finite type. -/
theorem irreducibleSpace_of_connectedSpace_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)]
    [IsLocallyNoetherian G] [ConnectedSpace G] : IrreducibleSpace G := by
  have hd := pairwiseDisjoint_irreducibleComponents_of_grpObj f
  obtain ⟨x⟩ := (inferInstance : Nonempty G)
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hopen := isOpen_of_mem_irreducibleComponents_of_locallyFinite hd
    locallyFinite_irreducibleComponents_of_pairwiseDisjoint _ hZ
  have huniv : irreducibleComponent x = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents _ hZ, hopen⟩
      ⟨x, mem_irreducibleComponent⟩
  rw [irreducibleSpace_def, Set.top_eq_univ, ← huniv]
  exact isIrreducible_irreducibleComponent

end AlgebraicGeometry
