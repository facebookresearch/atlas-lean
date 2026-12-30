/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticProEtaleCoefficientSources
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Finite limits of the étale-to-pro-étale inverse image

The comma categories of the embedding are filtered after passage to opposites. Thus the
pointwise left Kan extension preserves finite limits of types, as does its sheafification.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry AnalyticTateAdicModels AnalyticProEtaleCoefficientSources
open AnalyticProObjectSites

@[expose] public noncomputable section
namespace MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
/-- The étale embedding in the analytic pro-étale site is representably flat. -/
theorem flat (p : ℕ) (X : AnalyticAdicSpace p) : RepresentablyFlat (etaleInclusion p X) := by
  let Y := ObjectProperty.lift (IsProEtaleObject p X) yoneda (fun U
      => ⟨etalePresentation p X U.unop⟩)
  let flatY : RepresentablyCoflat Y := ⟨fun U => by
    let incl := ObjectProperty.ι (IsProEtaleObject p X)
    let filteredAmbient : IsFiltered (CostructuredArrow (Y ⋙ incl) (incl.obj U)) :=
      (IsIndObject.mk (Classical.choice U.property).ind).isFiltered
    exact IsFiltered.of_equivalence (CostructuredArrow.post Y incl U).asEquivalence.symm⟩
  change RepresentablyFlat ((opOpEquivalence (AnalyticProObjectSites.Etale p X)).inverse ⋙ Y.op)
  infer_instance

private def evaluationIso {C D : Type 1} [Category.{0} C] [Category.{1} D]
    (F : C ⥤ D) (V : D) :
    (Functor.whiskeringLeft _ _ (Type 1)).obj (CostructuredArrow.proj F V) ⋙ colim ≅
      F.lan ⋙ (evaluation D (Type 1)).obj V := by
  refine NatIso.ofComponents (fun P => (F.leftKanExtensionObjIsoColimit P V).symm) ?_
  intro P Q a
  apply colimit.hom_ext
  intro j
  dsimp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, colim_map, Iso.symm_hom,
    evaluation_obj_map]
  erw [ι_colimMap_assoc (Functor.whiskerLeft (CostructuredArrow.proj F V) a) j,
    F.ι_leftKanExtensionObjIsoColimit_inv Q V j,
    F.ι_leftKanExtensionObjIsoColimit_inv_assoc P V j]
  change a.app j.left ≫ (F.leftKanExtensionUnit Q).app j.left ≫ _ = _
  have nat := congr_app (F.lanUnit.naturality a) j.left
  change a.app j.left ≫ (F.leftKanExtensionUnit Q).app j.left =
    (F.leftKanExtensionUnit P).app j.left ≫ (F.lan.map a).app (F.obj j.left) at nat
  erw [← Category.assoc, nat, Category.assoc, (F.lan.map a).naturality j.hom]
  rfl

private theorem lanLex {C D : Type 1} [Category.{0} C] [Category.{1} D]
    (F : C ⥤ D) [RepresentablyFlat F] : PreservesFiniteLimits (F.op.lan (H := Type 1)) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{1}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation
  intro V
  exact preservesLimitsOfShape_of_natIso (evaluationIso F.op V)

/-- Inverse image along the continuous étale embedding preserves finite limits of type-valued
sheaves. -/
theorem lex (p : ℕ) (X : AnalyticAdicSpace p) (P : PointRealization p X)
    [(etaleInclusion p X).IsContinuous (AnalyticDiamondEtaleSites.analyticEtaleTopology p X)
      (proTopology p X P)] : PreservesFiniteLimits ((etaleInclusion p X).sheafPullback (Type 1)
        (AnalyticDiamondEtaleSites.analyticEtaleTopology p X) (proTopology p X P)) := by
  let hflat := flat p X
  let hlex := lanLex (etaleInclusion p X)
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits
end MathlibExt.AlgebraicGeometry.ProEtaleDeRhamSourceConstruction
