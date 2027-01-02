/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The ind-category argument adapts `Mathlib/CategoryTheory/Abelian/Indization.lean`
and `Mathlib/CategoryTheory/Preadditive/Indization.lean` (Mathlib):
Copyright (c) 2025 Markus Himmel. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Markus Himmel
-/
module

public import MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# The abelian category of compactly supported sheaves and its ind-category

Outside a closed compact set containing the supports, taking stalks sends a finite product,
a subobject, or a quotient to zero. For the ind-category we use small filtered presentations;
we do not assume that the category of compactly supported sheaves is small.

## References

* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Theorem 8.6.5(i).
* —, *Ind-sheaves*, §4.1, Definition 4.1.2 (locally compact Hausdorff, countable base; here any X).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafSourceRequests

open CategoryTheory CategoryTheory.Limits ZeroObject
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves

/-- For a field `k` and a point `x` of a topological space `X`, send each sheaf of
`k`-vector spaces on `X` to its stalk at `x`. -/
public abbrev stalkAt (k : Type) [Field k] {X : TopCat.{0}} (x : X) :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x

private theorem compact_of_vanishes {k : Type} [Field k] {X : TopCat.{0}}
    (F : OrdinarySheaf k X) {s : Set X} (hs : IsCompact s) (hc : IsClosed s)
    (h : ∀ x ∉ s, IsZero ((stalkAt k x).obj F)) : IsCompactSupported k X F :=
  hs.of_isClosed_subset isClosed_closure ((ordinarySupport_subset_iff k X F hc).2 h)

private theorem stalk_zero_off_support {k : Type} [Field k] {X : TopCat.{0}}
    (F : OrdinarySheaf k X) (x : X) (hx : x ∉ ordinarySupport k X F) :
    IsZero ((stalkAt k x).obj F) :=
  (ordinarySupport_subset_iff k X F isClosed_closure).1 Set.Subset.rfl x hx

private instance compactContainsZero (k : Type) [Field k] (X : TopCat.{0}) :
    (IsCompactSupported k X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, compact_of_vanishes _ isCompact_empty isClosed_empty
    (fun x _ ↦ (stalkAt k x).map_isZero (isZero_zero _))⟩

/-- Over a field `k` on any topological space `X`, a subsheaf of a compactly supported
sheaf of `k`-vector spaces has compact support. -/
public theorem compactSubobjects (k : Type) [Field k] (X : TopCat.{0}) :
    (IsCompactSupported k X).IsClosedUnderSubobjects where
  prop_of_mono {F G} f _ hG := compact_of_vanishes F hG isClosed_closure fun x hx ↦
    IsZero.of_mono ((stalkAt k x).map f) (stalk_zero_off_support G x hx)

/-- Over a field `k` on any topological space `X`, a quotient of a compactly supported
sheaf of `k`-vector spaces has compact support. -/
public theorem compactQuotients (k : Type) [Field k] (X : TopCat.{0}) :
    (IsCompactSupported k X).IsClosedUnderQuotients where
  prop_of_epi {F G} f _ hF := compact_of_vanishes G hF isClosed_closure fun x hx ↦
    IsZero.of_epi ((stalkAt k x).map f) (stalk_zero_off_support F x hx)

attribute [local instance] compactSubobjects compactQuotients

private instance compactFiniteProducts (k : Type) [Field k] (X : TopCat.{0}) :
    (IsCompactSupported k X).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro F ⟨p⟩
    let s (j : J) := ordinarySupport k X (p.diag.obj ⟨j⟩)
    refine compact_of_vanishes F (s := ⋃ j, s j)
      (isCompact_iUnion fun j ↦ p.prop_diag_obj ⟨j⟩)
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure) fun x hx ↦ ?_
    apply (isLimitOfPreserves (stalkAt k x) p.isLimit).isZero_pt
    apply Functor.isZero
    intro j
    exact stalk_zero_off_support _ x fun hj ↦ hx (Set.mem_iUnion.mpr ⟨j.as, hj⟩)⟩

-- Only the inclusion into left exact presheaves is needed, not an equivalence: the
-- chosen presentation is small even when the original category of generators is large.
private theorem indPresheafLeftExact {C : Type*} [Category.{0} C] (A : Ind C) :
    PreservesFiniteLimits ((Ind.inclusion C).obj A) := by
  let P := A.presentation
  let : HasExactColimitsOfShape P.I (Type 0) := ⟨inferInstance⟩
  exact ObjectProperty.preservesFiniteLimits.prop_of_isColimit P.coconeIsColimit
    (fun i ↦ inferInstanceAs (PreservesFiniteLimits (yoneda.obj (P.F.obj i))))

set_option backward.defeqAttrib.useBackward true in
@[instance_reducible] private def indAbelian (C : Type*) [Category.{0} C] [Abelian C] :
    Abelian (Ind C) := by
  let E := ObjectProperty.lift ObjectProperty.preservesFiniteLimits (Ind.inclusion C)
    indPresheafLeftExact
  letI : HasFiniteBiproducts Cᵒᵖ := Abelian.hasFiniteBiproducts
  let H := E ⋙ (AddCommGrpCat.leftExactFunctorForgetEquivalence Cᵒᵖ).inverse ⋙
    LeftExactFunctor.forget Cᵒᵖ AddCommGrpCat.{0}
  letI : Preadditive (Ind C) :=
    Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful H)
  letI : HasZeroObject (Ind C) := hasZeroObject_of_hasInitial_object
  haveI : ∀ {A B : Ind C} (f : A ⟶ B), IsIso (Abelian.coimageImageComparison f) := by
    intro A B f
    obtain ⟨I, _, _, F, G, φ, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    let e' : Arrow.mk (Abelian.coimageImageComparison f) ≅
        Arrow.mk (Abelian.coimageImageComparison ((Ind.lim I).map φ)) :=
      Abelian.coimageImageComparisonFunctor.mapIso e
    have := Iso.isIso_hom e'
    rw [Arrow.isIso_iff_isIso_of_isIso e'.hom,
      Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso (Ind.lim I) φ).inv]
    infer_instance
  exact Abelian.ofCoimageImageComparisonIsIso

/-- Actual compact-support sheaves, with their inherited hom-groups, form an abelian
category: kernels, cokernels and finite products of compactly supported sheaves are
compactly supported. Their ind-objects (with small filtered index categories) form an
abelian category, Kashiwara--Schapira, Categories and Sheaves, Theorem 8.6.5(i). -/
@[instance_reducible] public def actual_compact_sheaf_source (k : Type) [Field k] (X : TopCat.{0}) :
    CompactSheafSource k X where
  hasFiniteProducts := inferInstanceAs (HasFiniteProducts (IsCompactSupported k X).FullSubcategory)
  hasKernels := inferInstanceAs (HasKernels (IsCompactSupported k X).FullSubcategory)
  hasCokernels := inferInstanceAs (HasCokernels (IsCompactSupported k X).FullSubcategory)
  coimageImage f := by
    let : Abelian (CompactSheaf k X) :=
      inferInstanceAs (Abelian (IsCompactSupported k X).FullSubcategory)
    infer_instance
  indAbelian := by
    letI : Abelian (CompactSheaf k X) :=
      inferInstanceAs (Abelian (IsCompactSupported k X).FullSubcategory)
    exact indAbelian (CompactSheaf k X)

end WantedExt.AlgebraicGeometry.IndSheafSourceRequests
