/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSimplicialFunctor

/-! # Object and morphism tests for the native étale coefficient simplicial functor -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeneralEtaleCoefficientModels
open MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

variable (Λ : Type) [Ring Λ] (X : Scheme.{0}) (N : CoefficientDGOrdinarySource Λ X)

example (A : CoefficientComplexes Λ X) :
    (native_coefficient_simplicial_functor Λ X N).functor.obj A = sourceObject Λ X N A := rfl

example {A B : CoefficientComplexes Λ X} (f : A ⟶ B) :
    (native_coefficient_simplicial_functor Λ X N).functor.map f = sourceMorphism Λ X N f := rfl

example (A : CoefficientComplexes Λ X) : sourceMorphism Λ X N (𝟙 A) = 𝟙 (sourceObject Λ X N A) :=
  (native_coefficient_simplicial_functor Λ X N).functor.map_id A

example {A B C : CoefficientComplexes Λ X} (f : A ⟶ B) (g : B ⟶ C) :
    sourceMorphism Λ X N (f ≫ g) = sourceMorphism Λ X N f ≫ sourceMorphism Λ X N g :=
  (native_coefficient_simplicial_functor Λ X N).functor.map_comp f g

#print axioms native_coefficient_simplicial_functor

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSimplicialFunctor
