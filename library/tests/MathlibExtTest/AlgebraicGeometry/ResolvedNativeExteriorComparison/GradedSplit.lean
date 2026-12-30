/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.GradedSplit

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.Algebra.Homology
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u

variable {k : Type u} [CommRing k] {S : DGAlgebra k}
    (M : DGDerivedModules k (algebraCategory S))

example (x : (graded M.obj).V (-1)) :
    ∃ y, (graded M.obj).cover.f (-1) y = x :=
  (graded M.obj).cover_surjective _ x

example (L : ActionModel (algebraCategory S) (vertex S) M.obj)
    {X Y : Cochains k} {R : X ⊗ S.X ⟶ X} {R' : Y ⊗ S.X ⟶ Y}
    (hR : Balanced.RightAssociative S R) (hR' : Balanced.RightAssociative S R')
    (f : X ⟶ Y) (hf : Balanced.RightLinear R R' f)
    (h : ∀ i, Function.Bijective (f.f i)) (t : ℤ) :
    Function.Bijective ((Balanced.mapLeft (S := S.X) L.map f hf).f t) :=
  ⟨Balanced.mapLeft_injective L M.property hR hR' f hf (fun i => (h i).1) t,
    Balanced.mapLeft_surjective L M.property hR' f hf (fun i => (h i).2) t⟩
