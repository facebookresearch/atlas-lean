/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.DerivedSectionsTwoCellCoherence

/-!
# Composition and identity for continuous-site sections restriction

The original global-sections cone determines the sections map of a composite
continuous site functor. The native restriction-composition isomorphism supplies
the target comparison. An identity site functor similarly gives the inverse of
the native identity comparison after applying global sections.

These equations are established before deriving any functor. In particular,
restriction need not preserve injective objects.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SiteRestriction

open Limits

universe uC vC uD vD uE vE uA vA

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (L : GrothendieckTopology E)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [HasSheafify J A] [HasSheafify K A] [HasSheafify L A]
  [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]
  [HasGlobalSectionsFunctor L A]
  (f : C ⥤ D) (g : D ⥤ E)
  [Functor.IsContinuous.{vA} f J K] [Functor.IsContinuous.{vA} g K L]

local instance site_comp_continuous : Functor.IsContinuous.{vA} (f ⋙ g) J L :=
  Functor.isContinuous_comp f g J K L

/-- The second sections map, evaluated after restriction along the outer site functor. -/
def sectionsAfterRestriction :
    g.sheafPushforwardContinuous A K L ⋙ Sheaf.Γ K A ⟶
      g.sheafPushforwardContinuous A K L ⋙
        (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A) :=
  Functor.whiskerLeft (g.sheafPushforwardContinuous A K L) (sectionsNatTrans J K A f)

@[simp]
theorem sectionsAfterRestriction_app (S : Sheaf L A) :
    (sectionsAfterRestriction J K L A f g).app S =
      sectionsMap J K A f ((g.sheafPushforwardContinuous A K L).obj S) := rfl

/-- The native composition comparison, with its sections target associated explicitly. -/
def sectionsCompositionIso :
    g.sheafPushforwardContinuous A K L ⋙
        (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A) ≅
      (f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A :=
  (Functor.associator (g.sheafPushforwardContinuous A K L)
      (f.sheafPushforwardContinuous A J K) (Sheaf.Γ J A)).symm ≪≫
    isoWhiskerRight
      (Functor.sheafPushforwardContinuousComp
        (F := f) (G := g) (A := A) (J := J) (K := K) (L := L))
      (Sheaf.Γ J A)

/-- The native comparison acts by the identity on each sections object. -/
@[simp]
theorem sectionsCompositionIso_hom_app (S : Sheaf L A) :
    (sectionsCompositionIso J K L A f g).hom.app S = 𝟙 _ := by
  change (𝟙 _) ≫ (Sheaf.Γ J A).map (𝟙 _) = 𝟙 _
  rw [Functor.map_id, Category.id_comp]

@[simp]
theorem sectionsCompositionIso_inv_app (S : Sheaf L A) :
    (sectionsCompositionIso J K L A f g).inv.app S = 𝟙 _ := by
  change (Sheaf.Γ J A).map (𝟙 _) ≫ (𝟙 _) = 𝟙 _
  rw [Functor.map_id, Category.comp_id]

/-- Composing the two original sections maps gives the composite-site map. -/
@[reassoc]
theorem sectionsMap_comp (S : Sheaf L A) :
    sectionsMap K L A g S ≫
        sectionsMap J K A f ((g.sheafPushforwardContinuous A K L).obj S) ≫
          (sectionsCompositionIso J K L A f g).hom.app S =
      sectionsMap J L A (f ⋙ g) S := by
  rw [sectionsCompositionIso_hom_app, Category.comp_id]
  apply (Sheaf.isLimitConeΓ (J := J) (A := A)
    (((f ⋙ g).sheafPushforwardContinuous A J L).obj S)).hom_ext
  intro U
  calc
    (sectionsMap K L A g S ≫
        sectionsMap J K A f ((g.sheafPushforwardContinuous A K L).obj S)) ≫
          Sheaf.ΓRes (J := J) (A := A)
            (((f ⋙ g).sheafPushforwardContinuous A J L).obj S) U =
        sectionsMap K L A g S ≫
          (sectionsMap J K A f ((g.sheafPushforwardContinuous A K L).obj S) ≫
            Sheaf.ΓRes (J := J) (A := A)
              ((f.sheafPushforwardContinuous A J K).obj
                ((g.sheafPushforwardContinuous A K L).obj S)) U) :=
      Category.assoc _ _ _
    _ = sectionsMap K L A g S ≫
        Sheaf.ΓRes (J := K) (A := A)
          ((g.sheafPushforwardContinuous A K L).obj S) (f.op.obj U) :=
      congrArg (fun t => sectionsMap K L A g S ≫ t)
        (sectionsMap_res J K A f ((g.sheafPushforwardContinuous A K L).obj S) U)
    _ = Sheaf.ΓRes (J := L) (A := A) S (g.op.obj (f.op.obj U)) :=
      sectionsMap_res K L A g S (f.op.obj U)
    _ = sectionsMap J L A (f ⋙ g) S ≫
        Sheaf.ΓRes (J := J) (A := A)
          (((f ⋙ g).sheafPushforwardContinuous A J L).obj S) U :=
      (sectionsMap_res J L A (f ⋙ g) S U).symm

/-- The composition equation is equality of the actual sections transformations. -/
@[reassoc]
theorem sectionsNatTrans_comp :
    sectionsNatTrans K L A g ≫ sectionsAfterRestriction J K L A f g ≫
        (sectionsCompositionIso J K L A f g).hom =
      sectionsNatTrans J L A (f ⋙ g) := by
  ext S
  exact sectionsMap_comp J K L A f g S

/-- Restriction along the identity site functor has its native sections comparison. -/
def sectionsIdentityIso :
    (𝟭 C).sheafPushforwardContinuous A J J ⋙ Sheaf.Γ J A ≅ Sheaf.Γ J A :=
  isoWhiskerRight
      (Functor.sheafPushforwardContinuousId (C := C) (A := A) (J := J))
      (Sheaf.Γ J A) ≪≫
    Functor.leftUnitor (Sheaf.Γ J A)

@[simp]
theorem sectionsIdentityIso_hom_app (S : Sheaf J A) :
    (sectionsIdentityIso J A).hom.app S = 𝟙 _ := by
  change (Sheaf.Γ J A).map (𝟙 _) ≫ (𝟙 _) = 𝟙 _
  rw [Functor.map_id, Category.comp_id]

@[simp]
theorem sectionsIdentityIso_inv_app (S : Sheaf J A) :
    (sectionsIdentityIso J A).inv.app S = 𝟙 _ := by
  change (𝟙 _) ≫ (Sheaf.Γ J A).map (𝟙 _) = 𝟙 _
  rw [Functor.map_id, Category.id_comp]

/-- The identity-site sections map is the inverse of its native target comparison. -/
@[reassoc]
theorem sectionsMap_id (S : Sheaf J A) :
    sectionsMap J J A (𝟭 C) S ≫ (sectionsIdentityIso J A).hom.app S = 𝟙 _ := by
  rw [sectionsIdentityIso_hom_app, Category.comp_id]
  apply (Sheaf.isLimitConeΓ (J := J) (A := A) S).hom_ext
  intro U
  simpa only [Category.id_comp] using (sectionsMap_res J J A (𝟭 C) S U)

@[reassoc]
theorem sectionsNatTrans_id_comp_identity :
    sectionsNatTrans J J A (𝟭 C) ≫ (sectionsIdentityIso J A).hom = 𝟙 (Sheaf.Γ J A) := by
  ext S
  exact sectionsMap_id J A S

/-- No extra isomorphism hypothesis is needed for the original identity sections map. -/
theorem sectionsNatTrans_id_eq_inv :
    sectionsNatTrans J J A (𝟭 C) = (sectionsIdentityIso J A).inv := by
  apply (cancel_mono (sectionsIdentityIso J A).hom).mp
  rw [sectionsNatTrans_id_comp_identity, Iso.inv_hom_id]

instance sectionsNatTrans_id_isIso : IsIso (sectionsNatTrans J J A (𝟭 C)) := by
  rw [sectionsNatTrans_id_eq_inv]
  infer_instance

end CategoryTheory.SiteRestriction
