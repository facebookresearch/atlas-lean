/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ContinuousGlobalSectionsComposition

/-!
# Ordinary derived sections: composition, identity, units and models

Every stage in a composition of site restrictions is derived on the original
source sheaf category. The intermediate stage is the right derivative of the
whiskered original sections transformation. This retains the enough-injectives
hypothesis on that source category and makes no injective-preservation claim
about either site restriction.

The native target comparisons give actual isomorphisms after right derivation.
Chosen resolutions compute the composite through its three original cochain
maps, and the canonical ordinary degree-zero unit respects the composition.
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

local instance gamma_J_additive : (Sheaf.Γ J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive

local instance gamma_K_additive : (Sheaf.Γ K A).Additive :=
  (constantSheafΓAdj K A).right_adjoint_additive

local instance gamma_L_additive : (Sheaf.Γ L A).Additive :=
  (constantSheafΓAdj L A).right_adjoint_additive

section Composition

variable [EnoughInjectives (Sheaf L A)]

/-- The second stage, derived on the original source sheaf category. -/
def ordinaryDerivedSectionsAfterRestriction (n : ℕ) :
    (g.sheafPushforwardContinuous A K L ⋙ Sheaf.Γ K A).rightDerived n ⟶
      (g.sheafPushforwardContinuous A K L ⋙
        (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A)).rightDerived n :=
  (sectionsAfterRestriction J K L A f g).rightDerived n

/-- The actual native composition target comparison after ordinary right derivation. -/
def ordinaryDerivedSectionsCompositionIso (n : ℕ) :
    (g.sheafPushforwardContinuous A K L ⋙
        (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A)).rightDerived n ≅
      ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A).rightDerived n where
  hom := (sectionsCompositionIso J K L A f g).hom.rightDerived n
  inv := (sectionsCompositionIso J K L A f g).inv.rightDerived n
  hom_inv_id := by
    rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]

/-- Composition survives ordinary right derivation with the actual target isomorphism. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_comp (n : ℕ) :
    ordinaryDerivedSectionsMap K L A g n ≫
        ordinaryDerivedSectionsAfterRestriction J K L A f g n ≫
          (ordinaryDerivedSectionsCompositionIso J K L A f g n).hom =
      ordinaryDerivedSectionsMap J L A (f ⋙ g) n := by
  change (sectionsNatTrans K L A g).rightDerived n ≫
      (sectionsAfterRestriction J K L A f g).rightDerived n ≫
        (sectionsCompositionIso J K L A f g).hom.rightDerived n =
    (sectionsNatTrans J L A (f ⋙ g)).rightDerived n
  calc
    _ = (sectionsNatTrans K L A g ≫ sectionsAfterRestriction J K L A f g ≫
        (sectionsCompositionIso J K L A f g).hom).rightDerived n := by
      simp only [NatTrans.rightDerived_comp]
    _ = _ := congrArg (fun α => α.rightDerived n) (sectionsNatTrans_comp J K L A f g)

/-- The composite map may be read in the unassociated intermediate target. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_comp_target_inv (n : ℕ) :
    ordinaryDerivedSectionsMap J L A (f ⋙ g) n ≫
        (ordinaryDerivedSectionsCompositionIso J K L A f g n).inv =
      ordinaryDerivedSectionsMap K L A g n ≫
        ordinaryDerivedSectionsAfterRestriction J K L A f g n := by
  have h := congrArg
    (fun α => α ≫ (ordinaryDerivedSectionsCompositionIso J K L A f g n).inv)
    (ordinaryDerivedSectionsMap_comp J K L A f g n)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

/-- The intermediate coefficient map respects the canonical ordinary unit. -/
@[reassoc]
theorem ordinaryDerivedSectionsAfterRestriction_zero_unit (S : Sheaf L A) :
    (sectionsAfterRestriction J K L A f g).app S ≫
        (g.sheafPushforwardContinuous A K L ⋙
          (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A)).toRightDerivedZero.app S =
      (g.sheafPushforwardContinuous A K L ⋙ Sheaf.Γ K A).toRightDerivedZero.app S ≫
        (ordinaryDerivedSectionsAfterRestriction J K L A f g 0).app S :=
  NatTrans.toRightDerivedZero_coefficient_naturality_app
    (sectionsAfterRestriction J K L A f g) S

/-- The original composite-site path is compatible with the actual canonical unit. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_comp_zero_unit (S : Sheaf L A) :
    sectionsMap K L A g S ≫
        (sectionsAfterRestriction J K L A f g).app S ≫
          (sectionsCompositionIso J K L A f g).hom.app S ≫
            ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A).toRightDerivedZero.app S =
      (Sheaf.Γ L A).toRightDerivedZero.app S ≫
        (ordinaryDerivedSectionsMap J L A (f ⋙ g) 0).app S := by
  calc
    _ = (sectionsMap K L A g S ≫
        sectionsMap J K A f ((g.sheafPushforwardContinuous A K L).obj S) ≫
          (sectionsCompositionIso J K L A f g).hom.app S) ≫
            ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A).toRightDerivedZero.app S := by
      simp only [sectionsAfterRestriction_app, Category.assoc]
    _ = sectionsMap J L A (f ⋙ g) S ≫
        ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A).toRightDerivedZero.app S := by
      rw [sectionsMap_comp]
    _ = _ := ordinaryDerivedSectionsMap_zero_unit J L A (f ⋙ g) S

/-- A source resolution computes the intermediate stage without resolving its restriction. -/
@[reassoc]
theorem ordinaryDerivedSectionsAfterRestriction_comp_model_hom
    (S : Sheaf L A) (I : InjectiveResolution S) (n : ℕ) :
    (ordinaryDerivedSectionsAfterRestriction J K L A f g n).app S ≫
        (I.isoRightDerivedObj
          (g.sheafPushforwardContinuous A K L ⋙
            (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A)) n).hom =
      (I.isoRightDerivedObj (g.sheafPushforwardContinuous A K L ⋙ Sheaf.Γ K A) n).hom ≫
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n).map
          (((sectionsAfterRestriction J K L A f g).mapHomologicalComplex
            (ComplexShape.up ℕ)).app I.cocomplex) :=
  I.rightDerived_coefficient_comp_model_hom (sectionsAfterRestriction J K L A f g) n

/-- The three-stage restriction path has its three actual coefficient cochain maps. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_comp_model_chain
    (S : Sheaf L A) (I : InjectiveResolution S) (n : ℕ) :
    (ordinaryDerivedSectionsMap K L A g n).app S ≫
        (ordinaryDerivedSectionsAfterRestriction J K L A f g n).app S ≫
          (ordinaryDerivedSectionsCompositionIso J K L A f g n).hom.app S ≫
            (I.isoRightDerivedObj
              ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A) n).hom =
      (I.isoRightDerivedObj (Sheaf.Γ L A) n).hom ≫
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n).map
          (((sectionsNatTrans K L A g).mapHomologicalComplex (ComplexShape.up ℕ)).app
              I.cocomplex ≫
            ((sectionsAfterRestriction J K L A f g).mapHomologicalComplex
              (ComplexShape.up ℕ)).app I.cocomplex ≫
            (((sectionsCompositionIso J K L A f g).hom).mapHomologicalComplex
              (ComplexShape.up ℕ)).app I.cocomplex) := by
  let u := sectionsNatTrans K L A g
  let v := sectionsAfterRestriction J K L A f g
  let w := (sectionsCompositionIso J K L A f g).hom
  have hc : ((u ≫ v ≫ w).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex =
      (u.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex ≫
        (v.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex ≫
          (w.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex := by
    ext i
    rfl
  have h := I.rightDerived_coefficient_comp_model_hom (u ≫ v ≫ w) n
  rw [hc] at h
  change (u.rightDerived n).app S ≫ (v.rightDerived n).app S ≫
      (w.rightDerived n).app S ≫
        (I.isoRightDerivedObj
          ((f ⋙ g).sheafPushforwardContinuous A J L ⋙ Sheaf.Γ J A) n).hom = _
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using h

end Composition

section Identity

variable [EnoughInjectives (Sheaf J A)]

/-- The native identity-site target comparison after ordinary right derivation. -/
def ordinaryDerivedSectionsIdentityIso (n : ℕ) :
    ((𝟭 C).sheafPushforwardContinuous A J J ⋙ Sheaf.Γ J A).rightDerived n ≅
      (Sheaf.Γ J A).rightDerived n where
  hom := (sectionsIdentityIso J A).hom.rightDerived n
  inv := (sectionsIdentityIso J A).inv.rightDerived n
  hom_inv_id := by
    rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]

/-- Identity-site restriction normalizes to the actual identity in every ordinary degree. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_id_comp_identity (n : ℕ) :
    ordinaryDerivedSectionsMap J J A (𝟭 C) n ≫
        (ordinaryDerivedSectionsIdentityIso J A n).hom =
      𝟙 ((Sheaf.Γ J A).rightDerived n) := by
  change (sectionsNatTrans J J A (𝟭 C)).rightDerived n ≫
      (sectionsIdentityIso J A).hom.rightDerived n = _
  rw [← NatTrans.rightDerived_comp, sectionsNatTrans_id_comp_identity,
    NatTrans.rightDerived_id]

/-- The identity-site ordinary map is the inverse of its canonical target comparison. -/
theorem ordinaryDerivedSectionsMap_id_eq_inv (n : ℕ) :
    ordinaryDerivedSectionsMap J J A (𝟭 C) n =
      (ordinaryDerivedSectionsIdentityIso J A n).inv := by
  apply (cancel_mono (ordinaryDerivedSectionsIdentityIso J A n).hom).mp
  rw [ordinaryDerivedSectionsMap_id_comp_identity, Iso.inv_hom_id]

end Identity

end CategoryTheory.SiteRestriction
