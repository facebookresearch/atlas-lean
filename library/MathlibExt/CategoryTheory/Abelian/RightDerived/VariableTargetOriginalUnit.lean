/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.VariableTargetDiagramTransport
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension

/-!
# Original degree-zero units in variable target diagrams

The source unit, postcomposed along a target diagram, is a natural
transformation of the raw and derived target diagrams. The inverse
canonical comparison transports it to the original degree-zero unit
of each composite coefficient functor. Target transformations retain
the same units before any evaluation or limit comparison.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive]

/-- Postcompose the original source unit in the given native target diagram. -/
def variableTargetPostUnit (U : J ⥤ (D ⥤ E)) :
    U ⋙ (whiskeringLeft C D E).obj F ⟶
      U ⋙ (whiskeringLeft C D E).obj (F.rightDerived 0) :=
  whiskerLeft U ((whiskeringLeft C D E).map F.toRightDerivedZero)

/-- Each component is the mapped source unit. -/
theorem variableTargetPostUnit_app (U : J ⥤ (D ⥤ E)) (j : J) :
    (variableTargetPostUnit F U).app j =
      whiskerRight F.toRightDerivedZero (U.obj j) := rfl

/-- Transport the original postcomposed unit through the native diagram comparison. -/
def variableTargetDerivedUnit (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] :
    U ⋙ (whiskeringLeft C D E).obj F ⟶
      (U ⋙ (whiskeringLeft C D E).obj F).rightDerivedMappedDiagram (𝟭 E) 0 :=
  variableTargetPostUnit F U ≫ (variableTargetDiagramTransportIso F U 0).inv

/-- The transported unit is characterized by the original mapped source unit. -/
theorem variableTargetDerivedUnit_comparison
    (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] :
    variableTargetDerivedUnit F U ≫ (variableTargetDiagramTransportIso F U 0).hom =
      variableTargetPostUnit F U := by
  simp only [variableTargetDerivedUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For an exact target the component is its original native derived unit. -/
theorem variableTargetDerivedUnit_app
    (U : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive]
    [∀ j, PreservesFiniteLimits (U.obj j)] [∀ j, PreservesFiniteColimits (U.obj j)]
    (j : J) (X : C) :
    ((variableTargetDerivedUnit F U).app j).app X =
      (F ⋙ U.obj j).toRightDerivedZero.app X := by
  apply (cancel_mono ((F.rightDerivedCompIso (U.obj j) 0).hom.app X)).mp
  have h := congrArg (fun t => (t.app j).app X) (variableTargetDerivedUnit_comparison F U)
  change ((variableTargetDerivedUnit F U).app j).app X ≫
      (F.rightDerivedCompIso (U.obj j) 0).hom.app X =
    (U.obj j).map (F.toRightDerivedZero.app X) at h
  exact h.trans (toRightDerivedZero_comp_rightDerivedCompIso_hom_app F (U.obj j) X).symm

/-- Every target transformation commutes with the original postcomposed units. -/
theorem variableTargetPostUnit_target_naturality
    (U V : J ⥤ (D ⥤ E)) (τ : U ⟶ V) :
    whiskerRight τ ((whiskeringLeft C D E).obj F) ≫ variableTargetPostUnit F V =
      variableTargetPostUnit F U ≫
        whiskerRight τ ((whiskeringLeft C D E).obj (F.rightDerived 0)) := by
  apply NatTrans.ext
  funext j
  apply NatTrans.ext
  funext X
  exact ((τ.app j).naturality (F.toRightDerivedZero.app X)).symm

/-- Target transformations commute with the original transported derived units. -/
theorem variableTargetDerivedUnit_target_naturality
    (U V : J ⥤ (D ⥤ E)) [∀ j, (U.obj j).Additive] [∀ j, (V.obj j).Additive]
    [∀ j, (U.obj j).PreservesHomology] [∀ j, (V.obj j).PreservesHomology]
    (τ : U ⟶ V) :
    whiskerRight τ ((whiskeringLeft C D E).obj F) ≫ variableTargetDerivedUnit F V =
      variableTargetDerivedUnit F U ≫
        rightDerivedMappedDiagramMap
          (U ⋙ (whiskeringLeft C D E).obj F)
          (V ⋙ (whiskeringLeft C D E).obj F)
          (whiskerRight τ ((whiskeringLeft C D E).obj F)) (𝟭 E) 0 := by
  apply (cancel_mono (variableTargetDiagramTransportIso F V 0).hom).mp
  calc
    _ = whiskerRight τ ((whiskeringLeft C D E).obj F) ≫
        variableTargetPostUnit F V := by
      rw [Category.assoc, variableTargetDerivedUnit_comparison]
    _ = variableTargetPostUnit F U ≫
        whiskerRight τ ((whiskeringLeft C D E).obj (F.rightDerived 0)) :=
      variableTargetPostUnit_target_naturality F U V τ
    _ = (variableTargetDerivedUnit F U ≫
        (variableTargetDiagramTransportIso F U 0).hom) ≫
        whiskerRight τ ((whiskeringLeft C D E).obj (F.rightDerived 0)) := by
      rw [variableTargetDerivedUnit_comparison]
    _ = _ := by
      rw [Category.assoc, ← variableTargetDiagramTransportIso_target_naturality,
        ← Category.assoc]

end CategoryTheory.Functor
