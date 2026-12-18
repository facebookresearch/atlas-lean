/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Tests for the restriction of the sheaf of relative Kähler differentials
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

#check @AlgebraicGeometry.Scheme.Hom.constToPresheaf_comp_app
#check @AlgebraicGeometry.Scheme.Hom.kaehlerDerivationPushforward
#check @AlgebraicGeometry.Scheme.Hom.kaehlerToPushforward
#check @AlgebraicGeometry.Scheme.Hom.kaehlerToPushforward_d
#check @AlgebraicGeometry.Scheme.Hom.constToPresheaf_comp_app_eq_appIso
#check @AlgebraicGeometry.Scheme.Hom.kaehlerDerivationRestrict
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictInv
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictInv_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictHom
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictHom_apply
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictInv_kaehlerRestrictHom
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictHom_kaehlerRestrictInv
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictIso
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictIso_inv_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerRestrictIso_hom_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerPullbackIso
#check @AlgebraicGeometry.Scheme.Hom.kaehlerIsoOfIso
#check @AlgebraicGeometry.Scheme.Hom.kaehlerDerivationOfEq
#check @AlgebraicGeometry.Scheme.Hom.kaehlerCongrHom
#check @AlgebraicGeometry.Scheme.Hom.kaehlerCongrHom_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerCongr
#check @AlgebraicGeometry.Scheme.Hom.kaehlerCongr_hom_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerCongr_inv_d
#check @AlgebraicGeometry.Scheme.kaehlerSpecΓAddEquiv
#check @AlgebraicGeometry.Scheme.kaehlerSpecΓAddEquiv_smul
#check @AlgebraicGeometry.Scheme.kaehlerSpecΓAddEquiv_d
#check @AlgebraicGeometry.IsAffineOpen.fromSpec_appTop
#check @AlgebraicGeometry.IsAffineOpen.fromSpec_image_top
#check @AlgebraicGeometry.IsAffineOpen.fromSpec_appIso_top_hom
#check @AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_Spec_map
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineSectionsIso
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineSectionsIso_hom_apply
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineSectionsIso_hom_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineSectionsIso_hom_smul
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineOpenEquiv
#check @AlgebraicGeometry.Scheme.Hom.kaehlerAffineOpenEquiv_d
#check @AlgebraicGeometry.Scheme.Hom.isQuasicoherent_kaehler_restrict_fromSpec

/-- Restriction of `Ω_{X/R}` to an open subscheme `U` of any scheme `X` over `R`. -/
noncomputable example (R : Type) [CommRing R] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of R))
    (U : X.Opens) : f.kaehler.restrict U.ι ≅ (U.ι ≫ f).kaehler :=
  f.kaehlerRestrictIso U.ι

/-- The structure morphism of `Spec ℤ[X]` over `ℤ`. -/
noncomputable abbrev polyStructMor :
    Spec (CommRingCat.of (Polynomial ℤ)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))

/-- The basic open `D(X)` of `Spec ℤ[X]`. -/
noncomputable abbrev basicOpenX : (Spec (CommRingCat.of (Polynomial ℤ))).Opens :=
  (Spec (CommRingCat.of (Polynomial ℤ))).basicOpen
    ((ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv Polynomial.X)

/-- The basic open `D(X)` of `Spec ℤ[X]` is affine. -/
lemma isAffineOpen_basicOpenX : IsAffineOpen basicOpenX :=
  (isAffineOpen_top _).basicOpen _

/-- On the basic open `D(X)` of `Spec ℤ[X]`, the sections of `Ω_{Spec ℤ[X]/ℤ}` are the Kähler
differentials of `Γ(Spec ℤ[X], D(X))` over `ℤ`. -/
noncomputable example :
    Γ(polyStructMor.kaehler, basicOpenX) ≃ₗ[Γ(Spec (CommRingCat.of (Polynomial ℤ)), basicOpenX)]
      CommRingCat.KaehlerDifferential (polyStructMor.constToPresheaf.app (op basicOpenX)) :=
  polyStructMor.kaehlerAffineOpenEquiv isAffineOpen_basicOpenX

/-- The isomorphism on `D(X)` is compatible with `d`. -/
example (s : Γ(Spec (CommRingCat.of (Polynomial ℤ)), basicOpenX)) :
    polyStructMor.kaehlerAffineOpenEquiv isAffineOpen_basicOpenX
      (polyStructMor.kaehlerDerivation.d (X := op basicOpenX) s) =
      CommRingCat.KaehlerDifferential.d s :=
  polyStructMor.kaehlerAffineOpenEquiv_d isAffineOpen_basicOpenX s
