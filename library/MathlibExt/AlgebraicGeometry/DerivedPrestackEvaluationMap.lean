/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation

/-!
# Naturality of derived prestack evaluation

Evaluation at the augmentation commutes with a simplex operator by naturality of the mapping
simplex, and with an algebra map by naturality of both the family and the augmentation.

Reference: Pantev, Toën, Vaquié and Vezzosi, *Shifted symplectic structures*, §2.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation

universe u

private theorem augmentation_square {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)
    {A B : SAlg k} (f : A ⟶ B) (n : SimplexCategoryᵒᵖ) :
    (((derivedSpecMap Q f).app B).app n) (affineAugmentationSimplex Q B n) =
      (((derivedSpecFunctor Q A).map f).app n) (affineAugmentationSimplex Q A n) := by
  apply Functor.functorHom_ext
  intro m φ
  exact NatTrans.congr_app (Q.augmentation.naturality f) m

private def evaluationAt {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)
    (X F : Prestack k) (R : FibrantReplacement F) (A : SAlg k) :
    (mappingPrestackFunctor k Q X F R).obj A ⊗ X.obj A ⟶ R.model.obj A where
  app n := ↾fun p => evaluateDegree Q X F R A n p.1 p.2
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    have h := types_congr_hom (NatTrans.congr_app (a.naturality θ (𝟙 n)) A)
      (ULift.up (affineAugmentationSimplex Q A n), x)
    change (a.app m (𝟙 n ≫ θ)).app A
      (ULift.up (affineAugmentationSimplex Q A m), (X.obj A).map θ x) =
        (R.model.obj A).map θ (evaluateDegree Q X F R A n a x) at h
    change (a.app m (θ ≫ 𝟙 m)).app A
      (ULift.up (affineAugmentationSimplex Q A m), (X.obj A).map θ x) =
        (R.model.obj A).map θ (evaluateDegree Q X F R A n a x)
    simpa only [Category.id_comp, Category.comp_id] using h

/-- **The evaluation map of a mapping prestack.** For a commutative ring $k$, a cofibrant
replacement functor $Q$ for simplicial commutative $k$-algebras, prestacks $X$ and $F$ over $k$ and
a fibrant replacement $R$ of $F$, with fibrant model $R(F)$: a morphism of prestacks
$\operatorname{Map}(X, F) \times X \to R(F)$ (`EvaluationModel`) from the product of the mapping
prestack `mappingPrestackFunctor k Q X F R` with $X$, whose value on every simplicial commutative
$k$-algebra $A$, simplicial degree $n$, mapping simplex $a$ and $x \in X(A)_n$ is the evaluation
`evaluateDegree`: the degree-$n$ component of the family $a$ at $A$, applied to the augmentation
$QA \to A$ and to $x$. -/
def derived_prestack_evaluation (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (X F : Prestack k)
    (R : FibrantReplacement F) : EvaluationModel Q X F R where
  map :=
    { app := evaluationAt Q X F R
      naturality A B f := by
        ext n : 1
        apply ConcreteCategory.hom_ext
        rintro ⟨a, x⟩
        have h := types_congr_hom ((a.app n (𝟙 n)).naturality f)
          (ULift.up (affineAugmentationSimplex Q A n), x)
        change (a.app n (𝟙 n)).app B
          (ULift.up (((derivedSpecMap Q f).app B).app n (affineAugmentationSimplex Q B n)),
            (X.map f).app n x) = (R.model.map f).app n (evaluateDegree Q X F R A n a x)
        rw [augmentation_square]
        exact h }
  value _ _ _ _ := rfl
