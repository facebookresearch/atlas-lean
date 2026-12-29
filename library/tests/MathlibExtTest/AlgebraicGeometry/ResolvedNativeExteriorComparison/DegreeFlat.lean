/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.DegreeFlat

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u

variable {k : Type u} [CommRing k]

example (n : SimplexCategory) (B : CommAlgCat.{u} k) (I : Ideal B) :
    IsAlgebraTrivialFibration (coinducedMap n (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))) := by
  refine ⟨?_, coinducedMap_weak n _⟩
  intro X Y i hi
  have : Mono i := SSet.modelCategoryQuillen.J_le_monomorphisms i hi
  exact coinducedMap_lifts n _ (Ideal.Quotient.mkₐ_surjective k I) i

example (Q : AlgebraReplacementFunctor k) (A : SAlg k) (i : SimplexCategoryᵒᵖ) :
    let R := (Q.functor.obj A).obj i
    Module.Flat R Ω[R⁄k] :=
  flat_differentials (Q.cofibrant A) i.unop
