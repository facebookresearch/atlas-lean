/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict

/-!
# Sheaves of modules and sections over affine opens

Modules over the slice at an affine open `V` are equivalent to modules over the spectrum of
`Γ(X, V)`, by `affineBridge`. The equivalence is compatible with unit modules and with restriction.
The global sections of the restriction to the affine chart are the sections over `V`, linearly over
`Γ(X, V)`, by `affineSectionsEquiv`.

## Historical source credit

The original affine bridge and section calculation are credited as
`Author: @junekim623`. The library extraction is by @toskua.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction along an isomorphism of schemes is an equivalence of their categories of sheaves
of modules. -/
def restrictEquivOfIso {S T : Scheme.{u}} (g : S ≅ T) : T.Modules ≌ S.Modules :=
  CategoryTheory.Equivalence.mk
    (restrictFunctor g.hom)
    (restrictFunctor g.inv)
    (((restrictFunctorCongr (f := g.inv ≫ g.hom) (g := 𝟙 T) g.inv_hom_id) ≪≫
        restrictFunctorId).symm ≪≫
      restrictFunctorComp g.inv g.hom)
    ((restrictFunctorComp g.hom g.inv).symm ≪≫
      (restrictFunctorCongr (f := g.hom ≫ g.inv) (g := 𝟙 S) g.hom_inv_id) ≪≫
        restrictFunctorId)

variable {X : Scheme.{u}}

/-- Sheaves of modules over the slice ring sheaf at an affine open are equivalent to modules over
the spectrum of its section ring. -/
def affineBridge (V : X.Opens) (hV : IsAffineOpen V) :
    SheafOfModules (X.ringCatSheaf.over V) ≌
      (Spec (CommRingCat.of Γ(X, V))).Modules :=
  (overEquiv V).trans (restrictEquivOfIso hV.isoSpec).symm

/-- The slice equivalence sends the unit module to the unit module of the open subscheme. -/
def overEquivUnitIso (V : X.Opens) :
    (overEquiv V).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over V)) ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf :=
  ((overEquiv V).functor.mapIso
      (Opens.sheafOfModulesEquivOverInverseUnit V X.ringCatSheaf)).symm ≪≫
    (overEquiv V).counitIso.app _

/-- The affine bridge preserves the unit module. -/
def affineBridgeUnitIso (V : X.Opens) (hV : IsAffineOpen V) :
    SheafOfModules.unit (Spec (CommRingCat.of Γ(X, V))).ringCatSheaf ≅
      (affineBridge V hV).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over V)) :=
  (((restrictFunctor hV.isoSpec.inv).mapIso (overEquivUnitIso V)) ≪≫
    restrictUnitIso hV.isoSpec.inv).symm

/-- The inverse affine bridge preserves the unit module. -/
def affineBridgeInvUnitIso (V : X.Opens) (hV : IsAffineOpen V) :
    SheafOfModules.unit (X.ringCatSheaf.over V) ≅
      (affineBridge V hV).inverse.obj
        (SheafOfModules.unit (Spec (CommRingCat.of Γ(X, V))).ringCatSheaf) :=
  (affineBridge V hV).unitIso.app _ ≪≫
    (affineBridge V hV).inverse.mapIso (affineBridgeUnitIso V hV).symm

/-- The affine bridge identifies restriction to the slice with restriction along the affine chart
morphism. -/
def affineBridgeObjIso (V : X.Opens) (hV : IsAffineOpen V) (N : X.Modules) :
    (affineBridge V hV).functor.obj (N.over V) ≅ N.restrict hV.fromSpec :=
  (restrictFunctor hV.isoSpec.inv).mapIso ((overFunctorEquiv V).app N) ≪≫
    (restrictFunctorComp hV.isoSpec.inv V.ι).symm.app N ≪≫
      (restrictFunctorCongr
        (show hV.isoSpec.inv ≫ V.ι = hV.fromSpec from rfl)).app N

/-- The inverse of `ΓSpecIso Γ(X, V)` followed by the inverse section isomorphism of the affine
chart at the top open is the transport map of the structure sheaf along the equality of the image
of the chart with `V`. -/
theorem ΓSpecIso_inv_appIso_inv (V : X.Opens) (hV : IsAffineOpen V) :
    (Scheme.ΓSpecIso (CommRingCat.of Γ(X, V))).inv ≫
        (hV.fromSpec.appIso (⊤ : (Spec (CommRingCat.of Γ(X, V))).Opens)).inv =
      X.presheaf.map (eqToHom hV.fromSpec_image_top).op := by
  have key : ∀ (f : op (⊤ : (Spec Γ(X, V)).Opens) ⟶
      op (⊤ : (Spec Γ(X, V)).Opens)),
      (Spec Γ(X, V)).presheaf.map f = 𝟙 _ := fun f => by
    rw [Subsingleton.elim f (𝟙 _)]
    exact CategoryTheory.Functor.map_id _ _
  rw [Iso.comp_inv_eq, Scheme.Hom.appIso_hom']
  simp [Scheme.Hom.appLE, hV.fromSpec_app_self, ← CategoryTheory.Functor.map_comp, key]
  rfl

/-- Global sections of the restriction to the affine chart are the sections over the affine open,
linearly over its section ring. -/
def affineSectionsEquiv (V : X.Opens) (hV : IsAffineOpen V) (N : X.Modules) :
    (moduleSpecΓFunctor.obj (N.restrict hV.fromSpec) : Type u) ≃ₗ[Γ(X, V)] Γ(N, V) where
  toFun x := N.presheaf.map (eqToHom hV.fromSpec_image_top.symm).op x
  invFun y := N.presheaf.map (eqToHom hV.fromSpec_image_top).op y
  map_add' x y := map_add _ _ _
  map_smul' a x := by
    have hact : (a • x : (moduleSpecΓFunctor.obj (N.restrict hV.fromSpec) : Type u)) =
        (show Γ(N, hV.fromSpec ''ᵁ ⊤) from
          ((hV.fromSpec.appIso (⊤ : (Spec (CommRingCat.of Γ(X, V))).Opens)).inv
            ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, V))).inv a)) •
          (show Γ(N, hV.fromSpec ''ᵁ ⊤) from x)) := rfl
    have hring : ((hV.fromSpec.appIso (⊤ : (Spec (CommRingCat.of Γ(X, V))).Opens)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(X, V))).inv a)) =
        X.presheaf.map (eqToHom hV.fromSpec_image_top).op a :=
      congr($(ΓSpecIso_inv_appIso_inv V hV) a)
    change N.presheaf.map _ (a • x) = _
    rw [hact, hring, N.map_smul]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  left_inv x := by
    have h : (N.presheaf.map (eqToHom hV.fromSpec_image_top.symm).op ≫
        N.presheaf.map (eqToHom hV.fromSpec_image_top).op) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
    exact congr($h x)
  right_inv y := by
    have h : (N.presheaf.map (eqToHom hV.fromSpec_image_top).op ≫
        N.presheaf.map (eqToHom hV.fromSpec_image_top.symm).op) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
    exact congr($h y)

end AlgebraicGeometry.Scheme.Modules

end
