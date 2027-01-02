/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# Adjunctions on bounded-below derived categories

Let `C` and `D` be abelian categories with enough injectives. An adjunction of additive functors
`F ⊣ G` descends to their bounded-below derived categories if the derived comparison for `F`
is invertible. We identify the unit on all bounded-below complexes, not only those of injectives.
-/

public noncomputable section

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (a : F ⊣ G)

private def cochainPlus : F.mapCochainComplexPlus ⊣ G.mapCochainComplexPlus where
  unit := a.unit.mapCochainComplexPlus
  counit := a.counit.mapCochainComplexPlus
  left_triangle_components K := ObjectProperty.hom_ext _ <| HomologicalComplex.hom_ext _ _
    (fun i ↦ a.left_triangle_components (K.obj.X i))
  right_triangle_components K := ObjectProperty.hom_ext _ <| HomologicalComplex.hom_ext _ _
    (fun i ↦ a.right_triangle_components (K.obj.X i))

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]

/-- An additive adjunction `F ⊣ G` between abelian categories with enough injectives induces
an adjunction on bounded-below derived categories if the derived comparison for `F` is invertible.
Its unit on a bounded-below complex is the degreewise unit followed by both derived comparisons. -/
def rightDerivedFunctorPlusWithUnit [IsIso F.rightDerivedFunctorPlusUnit] :
    { d : F.rightDerivedFunctorPlus ⊣ G.rightDerivedFunctorPlus // ∀ K : CochainComplex.Plus C,
      d.unit.app (DerivedCategory.Plus.Q.obj K) =
        DerivedCategory.Plus.Q.map (a.unit.mapCochainComplexPlus.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) } := by
  let W := CochainComplex.Plus.quasiIso C
  let V := CochainComplex.Plus.quasiIso D
  let L := F.rightDerivedFunctorPlus
  let S := G.rightDerivedFunctorPlus
  let e := asIso F.rightDerivedFunctorPlusUnit
  let u := G.rightDerivedFunctorPlusUnit
  letI leftDerived : L.IsLeftDerivedFunctor e.inv W := isLeftDerivedFunctor_of_inverts W L e.symm
  letI leftComposite : (L ⋙ S).IsLeftDerivedFunctor
      ((associator _ _ _).inv ≫ whiskerRight e.inv S) W :=
    isLeftDerivedFunctor_of_inverts W (L ⋙ S)
      ((associator _ L S).symm ≪≫ isoWhiskerRight e.symm S)
  -- Postcomposition preserves the right-derived universal property: check it on injectives.
  letI rightComposite : (S ⋙ L).IsRightDerivedFunctor
      (whiskerRight u L ≫ (associator _ _ _).hom) V := by
    apply LocalizerMorphism.Derives.isRightDerivedFunctor_of_isIso
      (Φ := CochainComplex.Plus.localizerMorphism D)
    · exact MorphismProperty.IsInvertedBy.of_comp _ _
        (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus G) L
    · intro K
      simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, Category.comp_id,
        CochainComplex.Plus.localizerMorphism_functor, u]
      infer_instance
  refine ⟨a.cochainPlus.derived W V e.inv u, fun K ↦ ?_⟩
  rw [← Category.assoc]
  exact (S.mapIso (e.symm.app K)).eq_comp_inv.mpr (a.cochainPlus.derivedη_fac_app W e.inv u K)

end CategoryTheory.Adjunction
