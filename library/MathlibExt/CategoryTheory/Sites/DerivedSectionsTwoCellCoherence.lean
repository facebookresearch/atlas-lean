/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ContinuousGlobalSectionsRestriction
public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientUnit

/-!
# Two-cell coherence of ordinary derived sections restriction

A natural transformation between continuous site functors induces the native
contravariant map between their sheaf restrictions. The original sections cones
show that this map intertwines their sections transformations. Applying the
ordinary right-derived functors retains the same coherence and the canonical
degree-zero unit square.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SiteRestriction

open Limits

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [HasSheafify J A] [HasSheafify K A]
  [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]
  {f g h : C ⥤ D}
  [Functor.IsContinuous.{vA} f J K] [Functor.IsContinuous.{vA} g J K]
  [Functor.IsContinuous.{vA} h J K]

/-- A continuous-site two-cell intertwines the original sections maps. -/
@[reassoc]
theorem sectionsMap_siteNatTrans (η : f ⟶ g) (S : Sheaf K A) :
    sectionsMap J K A g S ≫ (Sheaf.Γ J A).map
        ((Functor.sheafPushforwardContinuousNatTrans η A J K).app S) =
      sectionsMap J K A f S := by
  let ψ := (Functor.sheafPushforwardContinuousNatTrans η A J K).app S
  apply (Sheaf.isLimitConeΓ (J := J) (A := A)
    ((f.sheafPushforwardContinuous A J K).obj S)).hom_ext
  intro U
  have hψ : ψ.hom.app U = S.obj.map ((NatTrans.op η).app U) := rfl
  calc
    (sectionsMap J K A g S ≫ (Sheaf.Γ J A).map ψ) ≫
        Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj S) U =
        sectionsMap J K A g S ≫
          ((Sheaf.Γ J A).map ψ ≫
            Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj S) U) :=
      Category.assoc _ _ _
    _ = sectionsMap J K A g S ≫
        (Sheaf.ΓRes (J := J) (A := A) ((g.sheafPushforwardContinuous A J K).obj S) U ≫
          ψ.hom.app U) :=
      congrArg (fun z => sectionsMap J K A g S ≫ z) (Sheaf.ΓRes_naturality ψ U)
    _ = (sectionsMap J K A g S ≫
        Sheaf.ΓRes (J := J) (A := A) ((g.sheafPushforwardContinuous A J K).obj S) U) ≫
          ψ.hom.app U := (Category.assoc _ _ _).symm
    _ = Sheaf.ΓRes (J := K) (A := A) S (g.op.obj U) ≫ ψ.hom.app U :=
      congrArg (fun z => z ≫ ψ.hom.app U) (sectionsMap_res J K A g S U)
    _ = Sheaf.ΓRes (J := K) (A := A) S (g.op.obj U) ≫
        S.obj.map ((NatTrans.op η).app U) :=
      congrArg (fun z => Sheaf.ΓRes (J := K) (A := A) S (g.op.obj U) ≫ z) hψ
    _ = Sheaf.ΓRes (J := K) (A := A) S (f.op.obj U) :=
      Sheaf.ΓRes_map S ((NatTrans.op η).app U)
    _ = sectionsMap J K A f S ≫
        Sheaf.ΓRes (J := J) (A := A) ((f.sheafPushforwardContinuous A J K).obj S) U :=
      (sectionsMap_res J K A f S U).symm

/-- The two-cell sections square is an equality of natural transformations. -/
@[reassoc]
theorem sectionsNatTrans_siteNatTrans (η : f ⟶ g) :
    sectionsNatTrans J K A g ≫
      Functor.whiskerRight (Functor.sheafPushforwardContinuousNatTrans η A J K)
        (Sheaf.Γ J A) =
    sectionsNatTrans J K A f := by
  ext S
  exact sectionsMap_siteNatTrans J K A η S

/-- The native restriction map for a site identity two-cell is the identity. -/
@[simp]
theorem sheafPushforwardContinuousNatTrans_id :
    Functor.sheafPushforwardContinuousNatTrans (𝟙 f) A J K =
      𝟙 (f.sheafPushforwardContinuous A J K) := by
  ext S U
  change S.obj.map (𝟙 (f.op.obj U)) = 𝟙 _
  exact S.obj.map_id _

/-- Composing site two-cells reverses their native sheaf restriction maps. -/
@[reassoc]
theorem sheafPushforwardContinuousNatTrans_comp (η : f ⟶ g) (θ : g ⟶ h) :
    Functor.sheafPushforwardContinuousNatTrans (η ≫ θ) A J K =
      Functor.sheafPushforwardContinuousNatTrans θ A J K ≫
        Functor.sheafPushforwardContinuousNatTrans η A J K := by
  ext S U
  change S.obj.map ((NatTrans.op θ).app U ≫ (NatTrans.op η).app U) =
    S.obj.map ((NatTrans.op θ).app U) ≫ S.obj.map ((NatTrans.op η).app U)
  exact S.obj.map_comp _ _

local instance sections_source_additive : (Sheaf.Γ K A).Additive :=
  (constantSheafΓAdj K A).right_adjoint_additive

local instance sections_target_additive : (Sheaf.Γ J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive

variable [EnoughInjectives (Sheaf K A)]

/-- The original two-cell square survives ordinary right derivation in every degree. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_siteNatTrans (η : f ⟶ g) (n : ℕ) :
    ordinaryDerivedSectionsMap J K A g n ≫
      (Functor.whiskerRight (Functor.sheafPushforwardContinuousNatTrans η A J K)
        (Sheaf.Γ J A)).rightDerived n =
    ordinaryDerivedSectionsMap J K A f n := by
  change (sectionsNatTrans J K A g).rightDerived n ≫
      (Functor.whiskerRight (Functor.sheafPushforwardContinuousNatTrans η A J K)
        (Sheaf.Γ J A)).rightDerived n =
    (sectionsNatTrans J K A f).rightDerived n
  calc
    _ = (sectionsNatTrans J K A g ≫
        Functor.whiskerRight (Functor.sheafPushforwardContinuousNatTrans η A J K)
          (Sheaf.Γ J A)).rightDerived n :=
      (NatTrans.rightDerived_comp _ _ n).symm
    _ = (sectionsNatTrans J K A f).rightDerived n :=
      congrArg (fun α => α.rightDerived n) (sectionsNatTrans_siteNatTrans J K A η)

/-- The ordinary sections restriction is compatible with the canonical zeroth unit. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_zero_unit (S : Sheaf K A) :
    sectionsMap J K A f S ≫
        (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A).toRightDerivedZero.app S =
      (Sheaf.Γ K A).toRightDerivedZero.app S ≫
        (ordinaryDerivedSectionsMap J K A f 0).app S :=
  NatTrans.toRightDerivedZero_coefficient_naturality_app (sectionsNatTrans J K A f) S

/-- A chosen injective resolution computes the original ordinary restriction map. -/
@[reassoc]
theorem ordinaryDerivedSectionsMap_comp_model_hom
    (S : Sheaf K A) (I : InjectiveResolution S) (n : ℕ) :
    (ordinaryDerivedSectionsMap J K A f n).app S ≫
        (I.isoRightDerivedObj (f.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A) n).hom =
      (I.isoRightDerivedObj (Sheaf.Γ K A) n).hom ≫
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n).map
          (((sectionsNatTrans J K A f).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) :=
  I.rightDerived_coefficient_comp_model_hom (sectionsNatTrans J K A f) n

end CategoryTheory.SiteRestriction
