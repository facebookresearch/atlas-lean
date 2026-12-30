/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Bounded-below cochain functors and adjunctions

An adjunction between additive functors on preadditive categories acts degreewise on bounded-below
cochain complexes. For an additive functor between abelian categories whose source has enough
injectives, postcomposition preserves the right derived extension: the comparison remains an
isomorphism on each bounded-below complex of injectives.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

/-- An additive adjunction on preadditive categories induces an adjunction on their bounded-below
cochain complexes, with the unit and counit applied in each degree. -/
def Adjunction.mapCochainComplexPlus {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    (a : F ⊣ G) : F.mapCochainComplexPlus ⊣ G.mapCochainComplexPlus where
  unit := a.unit.mapCochainComplexPlus
  counit := a.counit.mapCochainComplexPlus
  left_triangle_components K := by
    ext n : 3
    exact a.left_triangle_components (K.obj.X n)
  right_triangle_components K := by
    ext n : 3
    exact a.right_triangle_components (K.obj.X n)

/-- Let `F : C ⥤ D` be an additive functor between abelian categories, with enough injectives
in `C`. Postcomposition by any functor out of the bounded-below derived category of `D` preserves
the right derived extension of `F` on bounded-below cochain complexes. -/
theorem Functor.isRightDerivedFunctor_rightDerivedFunctorPlus_comp {C D H : Type*}
    [Category* C] [Category* D] [Category* H]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (P : DerivedCategory.Plus D ⥤ H) :
    (F.rightDerivedFunctorPlus ⋙ P).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorPlusUnit P ≫ (Functor.associator _ _ _).hom)
      (CochainComplex.Plus.quasiIso C) := by
  have h : (CochainComplex.Plus.localizerMorphism C).Derives
      ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ P) :=
    MorphismProperty.IsInvertedBy.of_comp _ _
      (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F) P
  apply h.isRightDerivedFunctor_of_isIso
  intro I
  dsimp
  infer_instance

end CategoryTheory
