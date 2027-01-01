/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjective
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The derived adjunction for an exact left adjoint

An exact left adjoint of a functor `F` induces a left adjoint of the right derived functor of `F` on
unbounded derived categories (`adjD`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace MathlibExt.DerivedAdjunction

open RightDerivedKInjective

universe w v u v' u' wC wD

noncomputable section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{wD} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [IsGrothendieckAbelian.{w} ℬ]
  [HasDerivedCategory.{wC} ℬ]
  {G : 𝒜 ⥤ ℬ} {F : ℬ ⥤ 𝒜} (adj : G ⊣ F) [G.Additive] [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

section
omit [HasDerivedCategory.{wD} 𝒜] [IsGrothendieckAbelian.{w} ℬ] [HasDerivedCategory.{wC} ℬ]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

-- The termwise adjunction on complexes.
@[simps]
def adjC : G.mapHomologicalComplex (ComplexShape.up ℤ) ⊣
    F.mapHomologicalComplex (ComplexShape.up ℤ) where
  unit := { app := fun K => { f := fun i => adj.unit.app (K.X i) } }
  counit := { app := fun K => { f := fun i => adj.counit.app (K.X i) } }

end

variable {RF : DerivedCategory ℬ ⥤ DerivedCategory 𝒜}
  (β : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [hβ : RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ))]

/-- **Derived adjunction of an exact left adjoint.** Let `G : 𝒜 ⥤ ℬ` be an additive exact functor of
abelian categories, where `ℬ` is a Grothendieck abelian category, let `F` be an additive right
adjoint of `G`, and let `RF` be a right derived functor of `F` on unbounded derived categories. The
functor that `G` induces on derived categories is left adjoint to `RF`. -/
def adjD : G.mapDerivedCategory ⊣ RF := by
  have h1 : G.mapDerivedCategory.IsLeftDerivedFunctor G.mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ G.mapDerivedCategory G.mapDerivedCategoryFactors
  have h2 : (G.mapDerivedCategory ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight G.mapDerivedCategoryFactors.hom RF)
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ (G.mapDerivedCategory ⋙ RF)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight G.mapDerivedCategoryFactors RF)
  have h3 : (RF ⋙ G.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β G.mapDerivedCategory ≫ (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ)) := by
    have h4 : (localizer ℬ).Derives ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) ⋙ G.mapDerivedCategory) := by
      intro K L f hf
      have := derives F f hf
      exact (inferInstance : IsIso (G.mapDerivedCategory.map (((localizer ℬ).functor ⋙
        F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map f)))
    refine h4.isRightDerivedFunctor_of_isIso _ fun J => ?_
    have h5 : IsIso (β.app J.obj) := by
      have := J.property
      exact isIso_unit F β J.obj
    have h6 : IsIso (G.mapDerivedCategory.map (β.app J.obj)) := inferInstance
    dsimp
    rw [Category.comp_id]
    exact h6
  exact (adjC adj).derived (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ)) G.mapDerivedCategoryFactors.hom β

lemma adjD_unit (K : CochainComplex 𝒜 ℤ) :
    (adjD adj β).unit.app (DerivedCategory.Q.obj K) ≫
        RF.map (G.mapDerivedCategoryFactors.hom.app K) =
      DerivedCategory.Q.map ((adjC adj).unit.app K) ≫
        β.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  have h2 : (G.mapDerivedCategory ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight G.mapDerivedCategoryFactors.hom RF)
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ (G.mapDerivedCategory ⋙ RF)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight G.mapDerivedCategoryFactors RF)
  exact (adjC adj).derivedη_fac_app (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
    G.mapDerivedCategoryFactors.hom β K

-- The derived adjunction on maps of complexes.
lemma adjD_homEquiv {K : CochainComplex 𝒜 ℤ} {L : CochainComplex ℬ ℤ}
    (f : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L) :
    (adjD adj β).homEquiv _ _ (G.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map f) =
      DerivedCategory.Q.map ((adjC adj).homEquiv _ _ f) ≫ β.app L := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := adjD_unit adj β K
  have h2 := β.naturality f
  dsimp at h1 h2 ⊢
  rw [← Category.assoc, h1, Category.assoc, ← h2, ← Category.assoc, ← Functor.map_comp]

end

end MathlibExt.DerivedAdjunction
