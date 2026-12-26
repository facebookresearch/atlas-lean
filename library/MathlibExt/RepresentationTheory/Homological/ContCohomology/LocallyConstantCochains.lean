/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectSystem
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Continuous cochains with discrete coefficients come from finite quotients

For a topological group `G`, a topological representation `A` of `G` over a commutative
topological ring `k` and a normal subgroup `H` of `G`, `ContinuousCohomology.inflationCochains H A`
is the map of homogeneous cochains `C•(G ⧸ H, A^H) ⟶ C•(G, A)` induced by the compatible pair of
the projection `G → G ⧸ H` and the inclusion `A^H → A`; on cohomology it is
`ContinuousCohomology.inflation H A` (`ContinuousCohomology.homologyMap_inflationCochains`).

* `ContinuousCohomology.inflationCochains_injective`: it is injective in every degree.
* `ContinuousCohomology.exists_inflationCochains_eq`: if `G` is compact and totally disconnected
  (for example profinite) and `A` is discrete with open stabilizers (a discrete `G`-module), every
  homogeneous cochain of `A` is the image of a cochain of `G ⧸ U` with values in `A^U`, for some
  open normal subgroup `U`.

Mathlib's homogeneous cochains in degree `n` are the invariants of `n + 1` nested spaces
`C(G, C(G, …, C(G, A)))`, with the compact-open topology. For compact `G` and discrete `A`, each
of these spaces is discrete, since a continuous map from a compact space to a discrete one is
locally constant with finite image. The proof is an induction on the nesting: a continuous map
`G → X` to a discrete `X` has finite image and is constant on the cosets of an open normal
subgroup, the stabilizer of the map under right translations being open.

## References

* R. Sharifi, *Group and Galois Cohomology*, lecture notes, Proposition 2.2.16 and its proof,
  pp. 67–68: a continuous cochain `f : Gⁱ → A` has finite image, lies in `A^M` for an open normal
  subgroup `M`, and factors through `(G/H)ⁱ` for an open normal subgroup `H`.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §4, before Proposition 4.2,
  p. 87, with footnote 6: the same argument for `r`-cochains.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- The map of homogeneous cochains `C•(G ⧸ H, A^H) ⟶ C•(G, A)` induced by the compatible pair of
-- the projection `G → G ⧸ H` and the inclusion `A^H → A`.
noncomputable def inflationCochains (H : Subgroup G) [H.Normal] (A : TopRep k G) :
    (A.quotientToInvariants H).homogeneousCochains ⟶ A.homogeneousCochains :=
  cochainsMap ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    (TopRep.ofHom ⟨Submodule.subtypeL
      (Representation.invariants (A.ρ.toRepresentation.comp H.subtype)), fun _ ↦ by
        ext
        rfl⟩)

-- On cohomology, `inflationCochains H A` is inflation.
theorem homologyMap_inflationCochains (H : Subgroup G) [H.Normal] (A : TopRep k G) (n : ℕ) :
    HomologicalComplex.homologyMap (inflationCochains H A) n = inflation H A n :=
  rfl

-- The levels of the resolution map underlying `inflationCochains H A`.
private noncomputable def infRes (H : Subgroup G) [H.Normal] (A : TopRep k G) (m : ℕ) :
    TopRep.res (QuotientGroup.mk' H) ((A.quotientToInvariants H).resolutionX m) ⟶
      A.resolutionX m :=
  resolutionMap ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    (TopRep.ofHom ⟨Submodule.subtypeL
      (Representation.invariants (A.ρ.toRepresentation.comp H.subtype)), fun _ ↦ by
        ext
        rfl⟩) m

private noncomputable def ι (H : Subgroup G) [H.Normal] (A : TopRep k G) (m : ℕ) :
    (A.quotientToInvariants H).resolutionX m → A.resolutionX m :=
  fun x ↦ (infRes H A m).hom x

private lemma ι_ρ (H : Subgroup G) [H.Normal] (A : TopRep k G) (m : ℕ) (g : G)
    (y : (A.quotientToInvariants H).resolutionX m) :
    ι H A m (((A.quotientToInvariants H).resolutionX m).ρ (QuotientGroup.mk g) y) =
      (A.resolutionX m).ρ g (ι H A m y) :=
  TopRep.hom_comm_apply (infRes H A m) g y

private lemma ι_injective (H : Subgroup G) [H.Normal] (A : TopRep k G) :
    ∀ m, Function.Injective (ι H A m)
  | 0 => fun _ _ h ↦ Subtype.ext h
  | m + 1 => fun F F' h ↦ by
    refine ContinuousMap.ext fun c ↦ ?_
    induction c using QuotientGroup.induction_on with
    | H g => exact ι_injective H A m (DFunLike.congr_fun h g)

-- A continuous map from a compact space to a discrete space is isolated for the compact-open
-- topology.
private lemma discreteTopology_continuousMap {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [CompactSpace K] [DiscreteTopology X] : DiscreteTopology C(K, X) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hfin : (Set.range f).Finite :=
    ((IsLocallyConstant.iff_continuous f).2 f.continuous).range_finite
  have heq : ({f} : Set C(K, X)) =
      ⋂ r ∈ Set.range f, {g : C(K, X) | Set.MapsTo g (f ⁻¹' {r}) {r}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl r _ x hx
      exact hx
    · intro h
      ext x
      exact h (f x) ⟨x, rfl⟩ (Set.mem_singleton (f x))
  rw [heq]
  exact hfin.isOpen_biInter fun r _ ↦ ContinuousMap.isOpen_setOfPred_mapsTo
    ((isClosed_discrete _).preimage f.continuous).isCompact (isOpen_discrete _)

private lemma discreteTopology_resolutionX [CompactSpace G] (A : TopRep k G)
    [DiscreteTopology A] : ∀ m, DiscreteTopology (A.resolutionX m)
  | 0 => ‹_›
  | m + 1 => by
    have := discreteTopology_resolutionX A m
    exact discreteTopology_continuousMap (K := G) (X := A.resolutionX m)

-- If `y` comes from `G ⧸ U` and `V ≤ U` is open, then it comes from `G ⧸ V`.
private lemma exists_ι_eq_of_le {U V : Subgroup G} [U.Normal] [V.Normal]
    (hV : IsOpen (V : Set G)) (h : V ≤ U) (A : TopRep k G) :
    ∀ m (y : (A.quotientToInvariants U).resolutionX m), ∃ z, ι V A m z = ι U A m y
  | 0, y => ⟨⟨y.1, fun g ↦ y.2 ⟨g, h g.2⟩⟩, rfl⟩
  | m + 1, y => by
    have := QuotientGroup.discreteTopology hV
    choose z hz using fun c : G ⧸ V ↦ exists_ι_eq_of_le hV h A m
      ((y : C(G ⧸ U, (A.quotientToInvariants U).resolutionX m))
        (QuotientGroup.map V U (MonoidHom.id G) h c))
    exact ⟨(⟨z, continuous_of_discreteTopology⟩ : C(G ⧸ V, _)),
      ContinuousMap.ext fun g ↦ hz (QuotientGroup.mk g)⟩

-- Every element of the `m`-th level of the resolution of a discrete `G`-module comes from
-- `G ⧸ U` for some open normal subgroup `U`.
private lemma exists_ι_eq [CompactSpace G] [ZeroDimensionalSpace G] (A : TopRep k G)
    [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) :
    ∀ m (x : A.resolutionX m), ∃ U : OpenNormalSubgroup G, ∃ y, ι U.toSubgroup A m y = x
  | 0, x => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hA x)
      (by simp)
    exact ⟨U, ⟨x, fun g ↦ hU g.2⟩, rfl⟩
  | m + 1, x => by
    have := discreteTopology_resolutionX A m
    have := discreteTopology_continuousMap (K := G) (X := A.resolutionX m)
    let x' : C(G, A.resolutionX m) := x
    -- `x'` is invariant under right translation by an open normal subgroup `V`
    let c : C(G, C(G, A.resolutionX m)) :=
      ContinuousMap.curry ⟨fun p : G × G ↦ x' (p.2 * p.1),
        x'.continuous.comp (continuous_snd.mul continuous_fst)⟩
    have hS : IsOpen {v : G | c v = x'} := (isOpen_discrete {x'}).preimage c.continuous
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS
      (ContinuousMap.ext fun g ↦ by simp [c])
    have hxV : ∀ g, ∀ v ∈ V.toSubgroup, x' (g * v) = x' g := fun g v hv ↦
      DFunLike.congr_fun (hV hv) g
    -- each of the finitely many values of `x'` comes from some `G ⧸ U r`
    have : Finite (Set.range x') :=
      (((IsLocallyConstant.iff_continuous x').2 x'.continuous).range_finite).to_subtype
    choose U y hy using fun r : Set.range x' ↦ exists_ι_eq A hA m r.1
    have : Nonempty (OpenNormalSubgroup G)ᵒᵈ := ⟨OrderDual.toDual V⟩
    have finiteValues := Set.finite_range fun r : Set.range x' ↦ OrderDual.toDual (U r)
    obtain ⟨M, hM⟩ := finiteValues.bddAbove
    let W : OpenNormalSubgroup G := V ⊓ OrderDual.ofDual M
    have hWV : W.toSubgroup ≤ V.toSubgroup := fun _ hg ↦ (inf_le_left : W ≤ V) hg
    have hWU : ∀ r, W.toSubgroup ≤ (U r).toSubgroup := fun r _ hg ↦
      ((inf_le_right : W ≤ OrderDual.ofDual M).trans (hM (Set.mem_range_self r))) hg
    have key : ∀ g : G, ∃ z, ι W.toSubgroup A m z = x' g := fun g ↦ by
      obtain ⟨z, hz⟩ := exists_ι_eq_of_le W.toOpenSubgroup.isOpen (hWU ⟨x' g, g, rfl⟩) A m
        (y ⟨x' g, g, rfl⟩)
      exact ⟨z, hz.trans (hy _)⟩
    choose z hz using key
    have := QuotientGroup.discreteTopology W.toOpenSubgroup.isOpen
    refine ⟨W, (⟨fun c ↦ z c.out, continuous_of_discreteTopology⟩ : C(G ⧸ W.toSubgroup, _)),
      ContinuousMap.ext fun g ↦ ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul W.toSubgroup g
    change ι W.toSubgroup A m (z (Quotient.out (QuotientGroup.mk g : G ⧸ W.toSubgroup))) = x' g
    rw [hz, hh, hxV g h (hWV h.2)]

-- `inflationCochains H A` is injective in every degree.
theorem inflationCochains_injective (H : Subgroup G) [H.Normal] (A : TopRep k G) (n : ℕ) :
    Function.Injective ((inflationCochains H A).f n).hom := fun _ _ hxy ↦
  Subtype.ext (ι_injective H A (n + 1) (congrArg Subtype.val hxy))

-- For `G` compact and totally disconnected and `A` discrete with open stabilizers, every
-- homogeneous cochain of `A` comes from `G ⧸ U` with values in `A^U`, for an open normal `U`.
theorem exists_inflationCochains_eq [CompactSpace G] [ZeroDimensionalSpace G] (A : TopRep k G)
    [DiscreteTopology A] (hA : ∀ a : A, IsOpen {g : G | A.ρ g a = a}) (n : ℕ)
    (x : A.homogeneousCochains.X n) :
    ∃ U : OpenNormalSubgroup G, ∃ y, ((inflationCochains U.toSubgroup A).f n).hom y = x := by
  obtain ⟨U, y, hy⟩ := exists_ι_eq A hA (n + 1) x.1
  refine ⟨U, ⟨y, ?_⟩, Subtype.ext hy⟩
  rw [ContRepresentation.mem_invariants]
  intro c
  induction c using QuotientGroup.induction_on with
  | H g =>
    apply ι_injective _ A (n + 1)
    rw [ι_ρ, hy]
    exact (ContRepresentation.mem_invariants _).1 x.2 g

end ContinuousCohomology

end
