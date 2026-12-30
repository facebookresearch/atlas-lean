/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison

/-!
# Postcomposition of comparisons to an injective resolution

The right-derived comparison for an additive homology-preserving
target functor commutes with the homology map induced by a map into
the chosen injective resolution.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- Postcomposition by an additive homology-preserving functor commutes with
the comparison induced by a cochain map to the chosen injective resolution.
The two routes use the canonical comparison for right derivation of a
composite and the canonical homology-preservation isomorphism, respectively. -/
@[reassoc]
theorem rightDerivedCompIso_hom_app_comp_resolutionMap
    (F : C ⥤ D) [F.Additive] (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
    {X : C} {K : CochainComplex C ℕ} (a : K ⟶ (injectiveResolution X).cocomplex) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((F ⋙ U).mapHomologicalComplex (ComplexShape.up ℕ)).map a) n ≫
      ((injectiveResolution X).isoRightDerivedObj (F ⋙ U) n).inv ≫
      (F.rightDerivedCompIso U n).hom.app X =
    (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.up ℕ) n U).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≫
      U.map (HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n ≫
        ((injectiveResolution X).isoRightDerivedObj F n).inv) := by
  let c := ComplexShape.up ℕ
  let R := injectiveResolution X
  let mapF := F.mapHomologicalComplex c
  let mapU := U.mapHomologicalComplex c
  let H := HomologicalComplex.homologyFunctor D c n
  let H' := HomologicalComplex.homologyFunctor E c n
  let f := mapF.map a
  let b := H'.map (mapU.map f)
  let e := HomologicalComplex.mapHomologyFunctorIso (c := c) n U
  let u := (R.isoRightDerivedObj F n).inv
  let J := R.isoRightDerivedObj (F ⋙ U) n
  have hcompare : (F.rightDerivedCompIso U n).hom.app X =
      J.hom ≫ e.hom.app (mapF.obj R.cocomplex) ≫ U.map u :=
    rightDerivedCompIso_hom_app F U n X
  have hcancel : J.inv ≫ (F.rightDerivedCompIso U n).hom.app X =
      e.hom.app (mapF.obj R.cocomplex) ≫ U.map u :=
    (congrArg (fun k => J.inv ≫ k) hcompare).trans (J.inv_hom_id_assoc _)
  have hnat : b ≫ e.hom.app (mapF.obj R.cocomplex) =
      e.hom.app (mapF.obj K) ≫ U.map (H.map f) :=
    e.hom.naturality f
  have hmap : b ≫ e.hom.app (mapF.obj R.cocomplex) ≫ U.map u =
      e.hom.app (mapF.obj K) ≫ U.map (H.map f ≫ u) := by
    rw [← Category.assoc, hnat, Category.assoc, ← U.map_comp (H.map f) u]
  change b ≫ J.inv ≫ (F.rightDerivedCompIso U n).hom.app X =
    e.hom.app (mapF.obj K) ≫ U.map (H.map f ≫ u)
  exact (congrArg (fun k => b ≫ k) hcancel).trans hmap

end CategoryTheory.Functor