/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluationMap
import Batteries.Tactic.Lint

/-! # Tests for the derived prestack evaluation map -/

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation

universe u

variable {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k)
  (X F : Prestack k) (R : FibrantReplacement F)

-- An ordinary family gives a constant mapping simplex. Evaluation recovers that family's
-- component on the augmentation and the chosen point, in every degree (including zero).
example (A : SAlg k) (n : SimplexCategoryᵒᵖ) (g : affineMapping k Q A ⊗ X ⟶ R.model)
    (x : (X.obj A).obj n) :
    (((derived_prestack_evaluation k Q X F R).map.app A).app n)
        (Functor.HomObj.ofNatTrans ((toSimplicial k).map g), x) =
      (g.app A).app n (ULift.up (affineAugmentationSimplex Q A n), x) :=
  (derived_prestack_evaluation k Q X F R).value A n _ x

-- The prescribed values determine the map, not just its action on constant families.
example (E : EvaluationModel Q X F R) : E.map = (derived_prestack_evaluation k Q X F R).map := by
  refine NatTrans.ext (funext fun A => NatTrans.ext (funext fun n => ?_))
  apply ConcreteCategory.hom_ext
  rintro ⟨a, x⟩
  exact (E.value A n a x).trans ((derived_prestack_evaluation k Q X F R).value A n a x).symm

#print axioms derived_prestack_evaluation

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluationMap
