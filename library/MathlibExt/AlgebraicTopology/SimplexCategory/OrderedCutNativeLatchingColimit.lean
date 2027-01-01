/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplexCategory.NativeLatchingCutIndexEquivalence
public import Mathlib.CategoryTheory.Limits.HasLimits

/-! The comparison uses the constructed index equivalence and preserves
the actual quotient arrows of the original ordered-cut diagram. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject.RezkOrderedCutColimit
open SimplexCategory.RezkSharpDegeneracy RezkCutIndexEquivalence
variable {C : Type u} [Category.{v} C]

/-- The actual ordered-cut cocone has the original quotient arrows as its legs. -/
def quotientCocone (X : SimplicialObject C) (n : ℕ) :
    Cocone (RezkOrderedCuts.diagram X n) where
  pt := X.obj (op ⦋n⦌)
  ι :=
    { app := fun T => X.map (cutQuotient T.1).op
      naturality := by
        intro T U f
        change (RezkOrderedCuts.diagram X n).map f ≫ X.map (cutQuotient U.1).op =
          X.map (cutQuotient T.1).op ≫ 𝟙 _
        rw [Category.comp_id]
        exact RezkOrderedCuts.diagram_degeneracy_triangle X n f }

/-- The original ordered-cut latching arrow is a colimit descent of those same legs. -/
def quotientLatchingMap (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)] :
    colimit (RezkOrderedCuts.diagram X n) ⟶ X.obj (op ⦋n⦌) :=
  colimit.desc _ (quotientCocone X n)

@[reassoc]
theorem quotientLatchingMap_ι (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    colimit.ι (RezkOrderedCuts.diagram X n) T ≫ quotientLatchingMap X n =
      X.map (cutQuotient T.1).op :=
  colimit.ι_desc (quotientCocone X n) T

/-- A simplicial morphism acts on the original cut diagram at the actual retained degree. -/
def quotientDiagramMap {X Y : SimplicialObject C} (eta : X ⟶ Y) (n : ℕ) :
    RezkOrderedCuts.diagram X n ⟶ RezkOrderedCuts.diagram Y n where
  app T := eta.app (op ⦋T.1.card⦌)
  naturality {T U} f := by
    change X.map (cutFactor T.1 U.1).op ≫ eta.app (op ⦋U.1.card⦌) =
      eta.app (op ⦋T.1.card⦌) ≫ Y.map (cutFactor T.1 U.1).op
    exact eta.naturality (cutFactor T.1 U.1).op

/-- The ordered-cut latching arrow is natural in every original simplicial morphism. -/
theorem quotientLatchingMap_naturality
    {X Y : SimplicialObject C} (eta : X ⟶ Y) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimit (RezkOrderedCuts.diagram Y n)] :
    colimMap (quotientDiagramMap eta n) ≫ quotientLatchingMap Y n =
      quotientLatchingMap X n ≫ eta.app (op ⦋n⦌) := by
  apply colimit.hom_ext
  intro T
  rw [ι_colimMap_assoc, quotientLatchingMap_ι, quotientLatchingMap_ι_assoc]
  change eta.app (op ⦋T.1.card⦌) ≫ Y.map (cutQuotient T.1).op =
    X.map (cutQuotient T.1).op ≫ eta.app (op ⦋n⦌)
  exact (eta.naturality (cutQuotient T.1).op).symm

/-- The actual reindexing colimit Iso goes from ordered cuts to the native latching object. -/
def quotientColimitIso (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (latchingIndex n) C] :
    colimit (RezkOrderedCuts.diagram X n) ≅ latchingObject X n :=
  HasColimit.isoOfEquivalence (orderedCutIndexEquivalence n)
    (Iso.refl (RezkOrderedCuts.diagram X n))

/-- The forward comparison carries every original cut leg to its actual native latching leg. -/
@[reassoc]
theorem quotientColimitIso_hom_ι (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (latchingIndex n) C]
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    colimit.ι (RezkOrderedCuts.diagram X n) T ≫ (quotientColimitIso X n).hom =
      latchingι X n ((orderedCutsToLatching n).obj T) := by
  have h := HasColimit.ι_isoOfEquivalence_hom (orderedCutIndexEquivalence n)
    (Iso.refl (RezkOrderedCuts.diagram X n)) T
  change colimit.ι (RezkOrderedCuts.diagram X n) T ≫ (quotientColimitIso X n).hom =
    𝟙 _ ≫ latchingι X n ((orderedCutsToLatching n).obj T) at h
  exact h.trans (Category.id_comp _)

/-- The inverse comparison at a native index uses the actual counit arrow and original cut leg. -/
theorem quotientColimitIso_inv_ι (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (latchingIndex n) C] (a : latchingIndex n) :
    latchingι X n a ≫ (quotientColimitIso X n).inv =
      X.map (((RezkCutIndexEquivalence.counitIso n).inv.app a).hom.left) ≫
        colimit.ι (RezkOrderedCuts.diagram X n) ((nativeLatchingToCuts n).obj a) := by
  have h := HasColimit.ι_isoOfEquivalence_inv (orderedCutIndexEquivalence n)
    (Iso.refl (RezkOrderedCuts.diagram X n)) a
  change latchingι X n a ≫ (quotientColimitIso X n).inv =
    (X.map (((RezkCutIndexEquivalence.counitIso n).inv.app a).hom.left) ≫ 𝟙 _) ≫
      colimit.ι (RezkOrderedCuts.diagram X n) ((nativeLatchingToCuts n).obj a) at h
  exact h.trans (congrArg (fun f => f ≫
    colimit.ι (RezkOrderedCuts.diagram X n) ((nativeLatchingToCuts n).obj a))
      (Category.comp_id _))

/-- Reindexing the actual cut diagram commutes with every original simplicial morphism. -/
theorem quotientColimitIso_naturality
    {X Y : SimplicialObject C} (eta : X ⟶ Y) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimit (RezkOrderedCuts.diagram Y n)]
    [HasColimitsOfShape (latchingIndex n) C] :
    colimMap (quotientDiagramMap eta n) ≫ (quotientColimitIso Y n).hom =
      (quotientColimitIso X n).hom ≫ (latchingObjectFunctor n).map eta := by
  apply colimit.hom_ext
  intro T
  rw [ι_colimMap_assoc, quotientColimitIso_hom_ι, quotientColimitIso_hom_ι_assoc]
  exact (latchingObjectFunctor_map_ι n eta ((orderedCutsToLatching n).obj T)).symm

/-- The colimit Iso preserves the original latching arrow, not merely its source object. -/
theorem quotientColimitIso_latchingMap (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (latchingIndex n) C] :
    (quotientColimitIso X n).hom ≫ latchingMap X n = quotientLatchingMap X n := by
  apply colimit.hom_ext
  intro T
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ latchingMap X n) (quotientColimitIso_hom_ι X n T)).trans
      ((RezkOrderedCuts.native_latching_leg X n T).trans
        (quotientLatchingMap_ι X n T).symm))

/-- The inverse comparison preserves the same original latching arrow too. -/
theorem quotientColimitIso_inv_latchingMap (X : SimplicialObject C) (n : ℕ)
    [HasColimit (RezkOrderedCuts.diagram X n)]
    [HasColimitsOfShape (latchingIndex n) C] :
    (quotientColimitIso X n).inv ≫ quotientLatchingMap X n = latchingMap X n := by
  rw [← quotientColimitIso_latchingMap, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The degree-zero comparison is constructed by the same exact index equivalence. -/
theorem quotientColimitIso_zero_hom_latchingMap (X : SimplicialObject C)
    [HasColimit (RezkOrderedCuts.diagram X 0)]
    [HasColimitsOfShape (latchingIndex 0) C] :
    (quotientColimitIso X 0).hom ≫ latchingMap X 0 = quotientLatchingMap X 0 :=
  quotientColimitIso_latchingMap X 0

end CategoryTheory.SimplicialObject.RezkOrderedCutColimit
