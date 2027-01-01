/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.ChangeOfRings
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentTargetTransport
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentDerived
public import Mathlib.CategoryTheory.Whiskering

/-!
# Actual polynomial cotangent maps under algebra target transport

The native target-change isomorphism is applied to the actual augmented
simplicial algebra. The native polynomial resolution map then gives the actual
map into the standard cotangent object of the changed algebra. Native alternating
comparison, Moore inclusion and normalization projection construct the resulting
chain map, followed by the genuine native derived-category image.

The input is an actual algebra map. No quasi-isomorphism of base-changed
resolutions or desired derived comparison is input. The ground ring is fixed
in this provider; changing the ground ring in a general ring square remains a
distinct mathematical provider.

Reference: Stacks Project Section 92.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial TensorProduct ChangeOfRings

universe u v w

namespace CommAlgCat

variable (k : Type u) [CommRing k] {A B : CommAlgCat.{max u v} k}

/-- The actual augmented algebra with its augmentation composed with g. -/
def cotangentAugmentedTarget (g : A ⟶ B)
    (P : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) :
    Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj B) :=
  Over.mk (P.hom ≫ (SimplicialObject.const (CommAlgCat.{max u v} k)).map g)

/-- The actual slice diagram agrees with postcomposition of its target. -/
def cotangentOverLiftTargetIso (g : A ⟶ B)
    (P : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) :
    Over.lift P.left P.hom ⋙ Over.map g ≅
      Over.lift P.left (cotangentAugmentedTarget k g P).hom :=
  NatIso.ofComponents (fun _ => Over.isoMk (Iso.refl _) rfl) (by
    intro i j f
    apply Over.OverMorphism.ext
    change P.left.map f ≫ 𝟙 _ = 𝟙 _ ≫ P.left.map f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Native target change for the complete actual cotangent simplicial object. -/
def cotangentSimplicialTargetIso (g : A ⟶ B)
    (P : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj A)) :
    cotangentSimplicial k A P ⋙ ModuleCat.extendScalars g.hom.toRingHom ≅
      cotangentSimplicial k B (cotangentAugmentedTarget k g P) :=
  Functor.associator (Over.lift P.left P.hom) (cotangentFunctor k A)
      (ModuleCat.extendScalars g.hom.toRingHom) ≪≫
    Functor.isoWhiskerLeft (Over.lift P.left P.hom) (cotangentTargetBaseChangeIso k g) ≪≫
    (Functor.associator (Over.lift P.left P.hom) (Over.map g) (cotangentFunctor k B)).symm ≪≫
    Functor.isoWhiskerRight (cotangentOverLiftTargetIso k g P) (cotangentFunctor k B)

/-- The actual polynomial resolution map with its target composed to B. -/
def polynomialResolutionTargetMap (g : A ⟶ B) :
    cotangentAugmentedTarget k g
      ((polynomialResolutionOverFunctor k A).obj (Over.mk (𝟙 A))) ⟶
        (polynomialResolutionOverFunctor k B).obj (Over.mk (𝟙 B)) :=
  Over.homMk (polynomialResolutionMap.{u, v} k g).left (by
    simp only [cotangentAugmentedTarget, polynomialResolutionOverFunctor,
      Functor.map_id, Category.comp_id, Category.assoc]
    exact (polynomialResolutionMap.{u, v} k g).w)

/-- The genuine B-linear simplicial map from the changed canonical cotangent model. -/
def cotangentCanonicalSimplicialTargetMap (g : A ⟶ B) :
    ((polynomialCotangentSimplicialFunctor k A).obj (Over.mk (𝟙 A))) ⋙
      ModuleCat.extendScalars g.hom.toRingHom ⟶
        (polynomialCotangentSimplicialFunctor k B).obj (Over.mk (𝟙 B)) :=
  (cotangentSimplicialTargetIso k g
      ((polynomialResolutionOverFunctor k A).obj (Over.mk (𝟙 A)))).hom ≫
    cotangentSimplicialMap k B (polynomialResolutionTargetMap k g)

/-- The actual chain map uses native inclusion, alternating transport and
normalization. Scalar extension is not assumed to preserve all kernels. -/
def cotangentCanonicalChainTargetMap (g : A ⟶ B) :
    ((ModuleCat.extendScalars g.hom.toRingHom).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (cotangentComplex k A) ⟶ cotangentComplex k B :=
  ((ModuleCat.extendScalars g.hom.toRingHom).mapHomologicalComplex
      (ComplexShape.down ℕ)).map
      (inclusionOfMooreComplexMap
        ((polynomialCotangentSimplicialFunctor k A).obj (Over.mk (𝟙 A)))) ≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.extendScalars g.hom.toRingHom)).hom.app
        ((polynomialCotangentSimplicialFunctor k A).obj (Over.mk (𝟙 A))) ≫
    (alternatingFaceMapComplex (ModuleCat.{max u v} B)).map
      (cotangentCanonicalSimplicialTargetMap k g) ≫
    DoldKan.PInftyToNormalizedMooreComplex
      ((polynomialCotangentSimplicialFunctor k B).obj (Over.mk (𝟙 B)))

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} B)]

/-- The genuine derived-category image of the actual canonical chain target map. -/
def cotangentDerivedTargetMap (g : A ⟶ B) :
    DerivedCategory.Q.obj
      ((((ModuleCat.extendScalars g.hom.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (cotangentComplex k A)).extend
          ComplexShape.embeddingDownNat) ⟶ cotangentDerived k B :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap
    (cotangentCanonicalChainTargetMap k g) ComplexShape.embeddingDownNat)

end CommAlgCat

end
