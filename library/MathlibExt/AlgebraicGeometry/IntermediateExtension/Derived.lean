/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Localization.Adjunction
public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Extension
public import MathlibExt.AlgebraicGeometry.IntersectionComplexes
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexesPullback

/-!
# The adjunction on derived sheaves

An adjunction between exact additive functors acts termwise on cochain complexes
and descends to the derived categories. An invertible unit stays invertible.
For an open embedding this applies to extension by zero and inverse image.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits
open ComplexAnalytification PerverseSheaves

attribute [local instance] HasDerivedCategory.standard

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (a : F ⊣ G)

/-- An adjunction of additive functors between abelian categories induces
an adjunction on integer-indexed cochain complexes by applying it in each degree. -/
def cochainAdjunction :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) where
  unit := a.unit.mapHomologicalComplex _
  counit := a.counit.mapHomologicalComplex _
  left_triangle_components K := by
    ext n
    exact a.left_triangle_components (K.X n)
  right_triangle_components K := by
    ext n
    exact a.right_triangle_components (K.X n)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance factors (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] :
    CatCommSq (H.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      H.mapDerivedCategory :=
  ⟨H.mapDerivedCategoryFactors.symm⟩

/-- An adjunction of exact additive functors between abelian categories induces an
adjunction on the derived categories by `Adjunction.localization`. -/
def derivedAdjunction : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  (cochainAdjunction a).localization DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ)) _ _

/-- An invertible unit for an adjunction of exact additive functors between abelian
categories induces an invertible unit on the derived categories. -/
instance derivedUnit [IsIso a.unit] : IsIso (derivedAdjunction a).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [← NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Q.objObjPreimageIso K)]
  unfold derivedAdjunction
  rw [Adjunction.localization_unit_app]
  have hu (L : CochainComplex C ℤ) : IsIso ((cochainAdjunction a).unit.app L) :=
    (NatIso.mapHomologicalComplex (asIso a.unit) (.up ℤ)).app L |>.isIso_hom
  infer_instance

/-- Homology in any degree of the derived image under an exact additive functor
between abelian categories is isomorphic to the image of homology in that degree,
by `Functor.mapHomologicalComplexHomologyIso` on a cochain representative. -/
def homologyIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (K : DerivedCategory C) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((DerivedCategory.homologyFunctor C n).obj K) := by
  let L := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  exact (DerivedCategory.homologyFunctor D n).mapIso
      (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app L) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
    (F.mapHomologicalComplexHomologyIso (.up ℤ) n).app L ≪≫
    F.mapIso (((DerivedCategory.homologyFunctorFactors C n).app L).symm ≪≫
      (DerivedCategory.homologyFunctor C n).mapIso e)

end

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  (j : U ⟶ X) (h : Topology.IsOpenEmbedding (spaceMap j))

/-- Derived restriction along a morphism of complex varieties, with source and target
restricted to bounded constructible complexes using `constructible_pullback`. -/
def restrict : (boundedConstructible X).FullSubcategory ⥤
    (boundedConstructible U).FullSubcategory :=
  (boundedConstructible U).lift
    ((boundedConstructible X).ι ⋙
      (ConstructibleComplexes.pullback ℚ (spaceMap j)).mapDerivedCategory)
    fun K => WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted.constructible_pullback
      ℚ U X j K.obj K.property

/-- If the map of complex points is an open embedding and derived extension by zero
preserves bounded constructibility, it gives a functor on bounded constructible complexes. -/
def extend (hb : ∀ K : (boundedConstructible U).FullSubcategory,
    boundedConstructible X ((extension h).mapDerivedCategory.obj K.obj)) :
    (boundedConstructible U).FullSubcategory ⥤ (boundedConstructible X).FullSubcategory :=
  (boundedConstructible X).lift ((boundedConstructible U).ι ⋙ (extension h).mapDerivedCategory) hb

variable (hb : ∀ K : (boundedConstructible U).FullSubcategory,
  boundedConstructible X ((extension h).mapDerivedCategory.obj K.obj))

/-- For a morphism of complex varieties inducing an open embedding on complex points,
if derived extension by zero preserves bounded constructibility, it is left adjoint
to restriction on the bounded constructible categories. -/
def boundedAdjunction : extend j h hb ⊣ restrict j :=
  (derivedAdjunction (adjunction h)).restrictFullyFaithful
    (boundedConstructible U).fullyFaithfulι (boundedConstructible X).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- For a morphism of complex varieties inducing an open embedding on complex points,
if derived extension by zero preserves bounded constructibility, the unit of its
adjunction with restriction on bounded constructible complexes is invertible. -/
instance boundedUnit : IsIso (boundedAdjunction j h hb).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [← isIso_iff_of_reflects_iso _ (boundedConstructible U).ι]
  unfold boundedAdjunction
  erw [Adjunction.map_restrictFullyFaithful_unit_app]
  dsimp only [Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  change IsIso ((derivedAdjunction (adjunction h)).unit.app K.obj)
  infer_instance

variable [PerverseSheafTheory U] [PerverseSheafTheory X]

/-- For a morphism of complex varieties equipped with rational perverse theories,
restriction on bounded constructible complexes commutes with integer shifts
by `ObjectProperty.commShiftLift`. -/
instance restrictCommShift : (restrict j).CommShift ℤ := by
  unfold restrict
  exact ObjectProperty.commShiftLift ..

/-- For a morphism of complex varieties equipped with rational perverse theories,
restriction on bounded constructible complexes is triangulated by
`ObjectProperty.isTriangulated_lift`. -/
instance restrictTriangulated : (restrict j).IsTriangulated := by
  unfold restrictCommShift restrict
  exact ObjectProperty.isTriangulated_lift ..

end MathlibExt.AlgebraicGeometry.IntermediateExtension
