/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Disk

open MathlibExt.Algebra.Homology
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u

variable {k : Type u} [CommRing k] {S : DGAlgebra k}
    (M : DGDerivedModules k (algebraCategory S))

example (U : GradedAction S) (f : U.Hom (graded M.obj))
    (h : ∀ i, Function.Surjective (f.f i)) :
    ∃ s : (graded M.obj).Hom U, (f.f 0).comp (s.f 0) = LinearMap.id := by
  obtain ⟨s, hs⟩ := GradedAction.exists_section M.property f h
  exact ⟨s, LinearMap.ext (hs 0)⟩

example (U : GradedAction S) (f : U.Hom (graded M.obj))
    (h : ∀ i, Function.Surjective (f.f i))
    (a : MathlibExt.DGSource.DGHom k (-1) (vertex S) (vertex S)) (x : (graded M.obj).V 0) :
    ∃ y : U.V 0, f.f 0 y = x ∧
      f.f (-1) (U.act (zero_add _) a y) = (graded M.obj).act (zero_add _) a x := by
  obtain ⟨s, hs⟩ := GradedAction.exists_section M.property f h
  exact ⟨s.f 0 x, hs 0 x, by rw [f.comm, hs]⟩
