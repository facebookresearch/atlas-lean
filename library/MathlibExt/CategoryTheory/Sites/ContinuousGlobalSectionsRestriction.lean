/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ContinuousSheafRestriction
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Canonical global-sections restriction

Restricting the global-sections cone along a continuous site functor gives
an map of sections into the restricted sheaf. The map commutes with every
object restriction and every sheaf morphism. Its ordinary right-derived maps use
the same natural transformation; no comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SiteRestriction

open Limits

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [HasSheafify J A] [HasSheafify K A]
  [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]
  (f : C ⥤ D) [Functor.IsContinuous.{vA} f J K]

/-- Restrict the limiting sections cone along the original site functor. -/
def sectionsMap (S : Sheaf K A) :
    (Sheaf.Γ K A).obj S ⟶ (Sheaf.Γ J A).obj ((f.sheafPushforwardContinuous A J K).obj S) :=
  (Sheaf.isLimitConeΓ (J := J) (A := A)
      ((f.sheafPushforwardContinuous A J K).obj S)).lift
    ((Sheaf.coneΓ (J := K) (A := A) S).whisker f.op)

/-- Evaluating the sections map on an object is the original sections restriction. -/
@[reassoc]
lemma sectionsMap_res (S : Sheaf K A) (U : Cᵒᵖ) :
    sectionsMap J K A f S ≫
        Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj S) U =
      Sheaf.ΓRes (J := K) (A := A) S (f.op.obj U) := by
  simpa only [sectionsMap, Sheaf.coneΓ_π_app] using
    (Sheaf.isLimitConeΓ (J := J) (A := A)
      ((f.sheafPushforwardContinuous A J K).obj S)).fac
      ((Sheaf.coneΓ (J := K) (A := A) S).whisker f.op) U

/-- Global-sections restriction is natural in the original coefficient sheaf. -/
def sectionsNatTrans :
    Sheaf.Γ K A ⟶ f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A where
  app S := sectionsMap J K A f S
  naturality S T α := by
    apply (Sheaf.isLimitConeΓ (J := J) (A := A)
      ((f.sheafPushforwardContinuous A J K).obj T)).hom_ext
    intro U
    change ((Sheaf.Γ K A).map α ≫ sectionsMap J K A f T) ≫
        Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj T) U =
      (sectionsMap J K A f S ≫ (Sheaf.Γ J A).map
        ((f.sheafPushforwardContinuous A J K).map α)) ≫
        Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj T) U
    rw [Category.assoc, sectionsMap_res, Sheaf.ΓRes_naturality]
    rw [Category.assoc, Sheaf.ΓRes_naturality]
    rw [← Category.assoc, sectionsMap_res]
    rfl

private instance globalSections_source_additive : (Sheaf.Γ K A).Additive :=
  (constantSheafΓAdj K A).right_adjoint_additive

private instance globalSections_target_additive : (Sheaf.Γ J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive

variable [EnoughInjectives (Sheaf K A)]

/-- Ordinary higher sections inherit the canonical restriction transformation. -/
def ordinaryDerivedSectionsMap (n : ℕ) :
    (Sheaf.Γ K A).rightDerived n ⟶
      (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A).rightDerived n :=
  (sectionsNatTrans J K A f).rightDerived n

end CategoryTheory.SiteRestriction
