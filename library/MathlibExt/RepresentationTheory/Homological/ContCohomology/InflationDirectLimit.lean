/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LocallyConstantCochains
public import Mathlib.Algebra.Colimit.Module
import MathlibExt.Algebra.Category.ModuleCat.Topology.Homology

/-!
# Cohomology as a direct limit over finite quotients

For a compact, zero-dimensional (for example profinite) group `G` and a discrete `G`-module `A`
over a commutative topological ring `k`, the inflation maps `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G, A)`, over the
open normal subgroups `U` of `G`, induce a bijection
`ContinuousCohomology.directLimitInflation A n : lim→_U Hⁿ(G ⧸ U, A^U) →ₗ[k] Hⁿ(G, A)`.

* `ContinuousCohomology.inflationCochainsTransition`: for normal subgroups `V ≤ U`, the cochain
  map `C•(G ⧸ U, A^U) ⟶ C•(G ⧸ V, A^V)`, with
  `ContinuousCohomology.inflationCochainsTransition_comp_inflationCochains`.
* `ContinuousCohomology.directLimitInflation_of`: the map on the image of a class of `G ⧸ U` is
  the inflation map of `U`.
* `ContinuousCohomology.bijective_directLimitInflation`: the bijection in degree `n`.
* `ContinuousCohomology.directLimitInflation_properties`: the page, with the direct system, the
  bijection in every degree, and the cochain-level statement in elementwise form.

## References

* R. Sharifi, *Group and Galois Cohomology*, lecture notes, Proposition 2.2.16 and its proof,
  pp. 67–68.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Proposition 4.2 and the
  construction before it, p. 87.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

open CategoryTheory HomologicalComplex

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] [TopologicalSpace k]

section Elementwise

variable {K L : CochainComplex (TopModuleCat.{w} k) ℕ} (n : ℕ)

private lemma π_naturality_apply (φ : K ⟶ L) (z : K.cycles n) :
    (homologyMap φ n).hom ((K.homologyπ n).hom z) = (L.homologyπ n).hom ((cyclesMap φ n).hom z) :=
  congrArg (fun f ↦ f.hom z) (homologyπ_naturality φ n)

private lemma cyclesMap_i_apply (φ : K ⟶ L) (z : K.cycles n) :
    (L.iCycles n).hom ((cyclesMap φ n).hom z) = (φ.f n).hom ((K.iCycles n).hom z) :=
  congrArg (fun f ↦ f.hom z) (cyclesMap_i φ n)

private lemma comm_apply (φ : K ⟶ L) (i j : ℕ) (x : K.X i) :
    (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) :=
  congrArg (fun f ↦ f.hom x) (φ.comm i j)

end Elementwise

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- For normal subgroups `V ≤ U`, the cochain map `C•(G ⧸ U, A^U) ⟶ C•(G ⧸ V, A^V)` of the
-- projection `G ⧸ V → G ⧸ U` and the inclusion `A^U ⊆ A^V`; on cohomology it is
-- `inflationTransition A h n`.
noncomputable def inflationCochainsTransition (A : TopRep k G) {U V : Subgroup G} [U.Normal]
    [V.Normal] (h : V ≤ U) :
    (A.quotientToInvariants U).homogeneousCochains ⟶
      (A.quotientToInvariants V).homogeneousCochains :=
  cochainsMap
    { toMonoidHom := QuotientGroup.map V U (MonoidHom.id G) h
      continuous_toFun := (QuotientGroup.isQuotientMap_mk V).continuous_iff.2
        (QuotientGroup.continuous_mk (N := U)) }
    (TopRep.ofHom
      { toContinuousLinearMap := (ContinuousLinearMap.id k A).restrict
          (p := Representation.invariants (A.ρ.toRepresentation.comp U.subtype))
          (q := Representation.invariants (A.ρ.toRepresentation.comp V.subtype))
          fun _ hx g ↦ hx ⟨g, h g.2⟩
        isIntertwining' := fun c ↦ by
          induction c using QuotientGroup.induction_on
          ext
          rfl })

-- Followed by the inflation cochain map of `V`, the transition is that of `U`.
theorem inflationCochainsTransition_comp_inflationCochains (A : TopRep k G) {U V : Subgroup G}
    [U.Normal] [V.Normal] (h : V ≤ U) :
    inflationCochainsTransition A h ≫ inflationCochains V A = inflationCochains U A :=
  (cochainsMap_comp _ _ _ _).symm

open scoped Classical in
-- The map `lim→_U Hⁿ(G ⧸ U, A^U) → Hⁿ(G, A)` induced by the inflation maps, over the open
-- normal subgroups `U` ordered by reverse inclusion.
noncomputable def directLimitInflation (A : TopRep k G) (n : ℕ) :
    Module.DirectLimit
      (fun U : (OpenNormalSubgroup G)ᵒᵈ ↦
        (continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup) :
          Type _))
      (fun U V h ↦ (inflationTransition A (U := (OrderDual.ofDual U).toSubgroup)
        (V := (OrderDual.ofDual V).toSubgroup) h n).hom.toLinearMap) →ₗ[k]
      (continuousCohomology n A : Type _) :=
  Module.DirectLimit.lift k _ _ _
    (fun U ↦ (inflation (OrderDual.ofDual U).toSubgroup A n).hom.toLinearMap)
    (fun U V h x ↦ congrArg (fun f ↦ f.hom x)
      (inflationTransition_comp_inflation A (U := (OrderDual.ofDual U).toSubgroup)
        (V := (OrderDual.ofDual V).toSubgroup) h n))

omit [IsTopologicalGroup G] in
private lemma nonempty_openNormalSubgroup : Nonempty (OpenNormalSubgroup G)ᵒᵈ :=
  ⟨OrderDual.toDual ⟨⊤, ⟨fun _ _ _ ↦ trivial⟩⟩⟩

open scoped Classical in
-- On the image of a class of `G ⧸ U`, the map is the inflation map of `U`.
@[simp]
lemma directLimitInflation_of (A : TopRep k G) (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵈ)
    (x : continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup)) :
    directLimitInflation A n (Module.DirectLimit.of k _ _ _ U x) =
      (inflation (OrderDual.ofDual U).toSubgroup A n).hom x :=
  Module.DirectLimit.lift_of _ _ _

open scoped Classical in
private lemma directLimitInflation_surjective [CompactSpace G] [ZeroDimensionalSpace G]
    (A : TopRep k G) [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) :
    Function.Surjective (directLimitInflation A n) := by
  intro c
  obtain ⟨z, rfl⟩ := A.homogeneousCochains.homologyπ_surjective _ n rfl c
  obtain ⟨U, y, hy⟩ := exists_inflationCochains_eq A hA n ((A.homogeneousCochains.iCycles n).hom z)
  let K := (A.quotientToInvariants U.toSubgroup).homogeneousCochains
  have hdy : (K.d n (n + 1)).hom y = 0 := by
    apply inflationCochains_injective U.toSubgroup A (n + 1)
    have h2 : (A.homogeneousCochains.d n (n + 1)).hom ((A.homogeneousCochains.iCycles n).hom z) =
        0 := congrArg (fun f ↦ f.hom z) (A.homogeneousCochains.iCycles_d n (n + 1))
    rw [← comm_apply, hy, h2, map_zero]
  obtain ⟨z', hz'⟩ : ∃ z' : K.cycles n, (K.iCycles n).hom z' = y :=
    ⟨_, ConcreteCategory.congr_hom (K.liftCycles_i (TopModuleCat.kerι (K.d n (n + 1)))
      (n + 1) (by simp) (TopModuleCat.kerι_comp _)) ⟨y, hdy⟩⟩
  refine ⟨Module.DirectLimit.of k _ _ _ (OrderDual.toDual U) ((K.homologyπ n).hom z'), ?_⟩
  refine (directLimitInflation_of A n _ _).trans ?_
  change (homologyMap (inflationCochains U.toSubgroup A) n).hom ((K.homologyπ n).hom z') =
    (A.homogeneousCochains.homologyπ n).hom z
  rw [π_naturality_apply]
  congr 1
  have hinj : Function.Injective (A.homogeneousCochains.iCycles n).hom :=
    (ModuleCat.mono_iff_injective ((forget₂ (TopModuleCat k) (ModuleCat k)).map
      (A.homogeneousCochains.iCycles n))).mp inferInstance
  apply hinj
  rw [cyclesMap_i_apply, hz', hy]

open scoped Classical in
private lemma directLimitInflation_injective [CompactSpace G] [ZeroDimensionalSpace G]
    (A : TopRep k G) [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) :
    Function.Injective (directLimitInflation A n) := by
  have := nonempty_openNormalSubgroup (G := G)
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨U, c, rfl⟩ := Module.DirectLimit.exists_of w
  let K := (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup).homogeneousCochains
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective _ n rfl c
  replace hw := (directLimitInflation_of A n _ _).symm.trans hw
  change (homologyMap (inflationCochains (OrderDual.ofDual U).toSubgroup A) n).hom
    ((K.homologyπ n).hom z) = 0 at hw
  rw [π_naturality_apply] at hw
  let p := (ComplexShape.up ℕ).prev n
  obtain ⟨w', hw'⟩ := (A.homogeneousCochains.homologyπ_eq_zero_iff_exists_boundary p n rfl _).mp hw
  obtain ⟨V, y, hy⟩ := exists_inflationCochains_eq A hA p w'
  let W : OpenNormalSubgroup G := OrderDual.ofDual U ⊓ V
  have hWU : W.toSubgroup ≤ (OrderDual.ofDual U).toSubgroup := fun _ hg ↦
    (inf_le_left : W ≤ OrderDual.ofDual U) hg
  have hWV : W.toSubgroup ≤ V.toSubgroup := fun _ hg ↦ (inf_le_right : W ≤ V) hg
  let L := (A.quotientToInvariants W.toSubgroup).homogeneousCochains
  have hinner : (inflationTransition A hWU n).hom ((K.homologyπ n).hom z) = 0 := by
    change (homologyMap (inflationCochainsTransition A hWU) n).hom _ = 0
    rw [π_naturality_apply]
    apply (L.homologyπ_eq_zero_iff_exists_boundary p n rfl _).mpr
    refine ⟨((inflationCochainsTransition A hWV).f p).hom y, ?_⟩
    apply inflationCochains_injective W.toSubgroup A n
    have hU : ((inflationCochains W.toSubgroup A).f n).hom
        (((inflationCochainsTransition A hWU).f n).hom ((K.iCycles n).hom z)) =
        ((inflationCochains (OrderDual.ofDual U).toSubgroup A).f n).hom ((K.iCycles n).hom z) :=
      congrArg (fun f ↦ (f.f n).hom ((K.iCycles n).hom z))
        (inflationCochainsTransition_comp_inflationCochains A hWU)
    have hV : ((inflationCochains W.toSubgroup A).f p).hom
        (((inflationCochainsTransition A hWV).f p).hom y) =
        ((inflationCochains V.toSubgroup A).f p).hom y :=
      congrArg (fun f ↦ (f.f p).hom y)
      (inflationCochainsTransition_comp_inflationCochains A hWV)
    rw [cyclesMap_i_apply, hU, ← cyclesMap_i_apply, hw',
      ← comm_apply (inflationCochains W.toSubgroup A), hV, hy]
  exact (Module.DirectLimit.of_f (hij := show U ≤ OrderDual.toDual W from
    (inf_le_left : W ≤ OrderDual.ofDual U))).symm.trans ((congrArg _ hinner).trans (map_zero _))

open scoped Classical in
-- For `G` compact and zero-dimensional and `A` discrete with open stabilizers, the map
-- `lim→_U Hⁿ(G ⧸ U, A^U) → Hⁿ(G, A)` induced by the inflation maps is bijective in degree `n`.
theorem bijective_directLimitInflation [CompactSpace G] [ZeroDimensionalSpace G]
    (A : TopRep k G) [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ) :
    Function.Bijective (directLimitInflation A n) :=
  ⟨directLimitInflation_injective A hA n, directLimitInflation_surjective A hA n⟩

open scoped Classical in
/-- **Cohomology as a direct limit over finite quotients.** Let `G` be a compact, zero-dimensional
(for example profinite) topological group and `A` a discrete `G`-module over a commutative
topological ring `k`, that is, a topological representation with the discrete topology whose
stabilizers are open. Over the open normal subgroups `U` of `G`, ordered by reverse inclusion:

1. the groups `Hⁿ(G ⧸ U, A^U)`, with the maps induced by the projections `G ⧸ V → G ⧸ U` and the
   inclusions `A^U ⊆ A^V`, form a direct system;
2. for every `n`, the map `lim→_U Hⁿ(G ⧸ U, A^U) → Hⁿ(G, A)` induced by the inflation maps is
   bijective;
3. on cochains, stated elementwise rather than as an isomorphism of complexes out of a colimit:
   the cochain maps `C•(G ⧸ U, A^U) ⟶ C•(G ⧸ V, A^V) ⟶ C•(G, A)` compose to the inflation cochain
   map of `U`, every inflation cochain map is injective in each degree, and every homogeneous
   cochain of `A` is the image of a cochain of some `G ⧸ U` with values in `A^U`. -/
theorem directLimitInflation_properties [CompactSpace G] [ZeroDimensionalSpace G]
    (A : TopRep k G) [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) :
    (∀ n : ℕ, DirectedSystem
      (fun U : (OpenNormalSubgroup G)ᵒᵈ ↦
        (continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup) :
          Type _))
      (fun U V h ↦ (inflationTransition A (U := (OrderDual.ofDual U).toSubgroup)
        (V := (OrderDual.ofDual V).toSubgroup) h n).hom)) ∧
    (∀ n : ℕ, Function.Bijective (directLimitInflation A n)) ∧
    ((∀ {U V : Subgroup G} [U.Normal] [V.Normal] (h : V ≤ U),
        inflationCochainsTransition A h ≫ inflationCochains V A = inflationCochains U A) ∧
      (∀ (U : Subgroup G) [U.Normal] (n : ℕ),
        Function.Injective ((inflationCochains U A).f n).hom) ∧
      ∀ (n : ℕ) (x : A.homogeneousCochains.X n),
        ∃ U : OpenNormalSubgroup G, ∃ y, ((inflationCochains U.toSubgroup A).f n).hom y = x) :=
  ⟨directedSystem_inflationTransition A,
    bijective_directLimitInflation A hA,
    fun h ↦ inflationCochainsTransition_comp_inflationCochains A h,
    fun U _ n ↦ inflationCochains_injective U A n,
    exists_inflationCochains_eq A hA⟩

end ContinuousCohomology

end
