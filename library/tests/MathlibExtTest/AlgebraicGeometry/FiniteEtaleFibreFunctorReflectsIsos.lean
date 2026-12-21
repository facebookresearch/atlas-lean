/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteEtaleFibreFunctorReflectsIsos

/-! # Tests for the reflection of isomorphisms by the geometric fibre functor -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

variable {X : Scheme.{u}} [ConnectedSpace X] {K : Type u} [Field K] (x : Spec (.of K) ⟶ X)

-- A geometric point with values in an algebraically closed field is a valid input.
example [IsAlgClosed K] {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((fibreFunctor x).map f)) : IsIso f :=
  isIso_of_bijective_fibreFunctor_map x f hf

-- The underlying morphism of schemes is then an isomorphism.
example [IsSepClosed K] {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((fibreFunctor x).map f)) : IsIso f.left := by
  have := isIso_of_bijective_fibreFunctor_map x f hf
  exact Functor.map_isIso (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _) f

-- The functor forms, used through `isIso_of_reflects_iso`.
example [IsSepClosed K] {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    [IsIso ((fibreFunctor x).map f)] : IsIso f := by
  have := reflectsIsomorphisms_fibreFunctor x
  exact isIso_of_reflects_iso f (fibreFunctor x)

example [IsSepClosed K] {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    [IsIso ((fintypeFibreFunctor x).map f)] : IsIso f := by
  have := reflectsIsomorphisms_fintypeFibreFunctor x
  exact isIso_of_reflects_iso f (fintypeFibreFunctor x)
