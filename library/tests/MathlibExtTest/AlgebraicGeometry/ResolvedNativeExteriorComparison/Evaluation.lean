/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Evaluation

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u

variable {k : Type u} [CommRing k]

example (n m : SimplexCategory) (B : CommAlgCat.{u} k)
    (x : (coinduced n B).obj (op m)) (g : n ⟶ m) :
    (coinduced n B).map g.op x (𝟙 n) = x g := by
  change x (𝟙 n ≫ g) = x g
  rw [Category.id_comp]

example (n : SimplexCategory) (A : Type u) [CommRing A] [Algebra k A] (I : Ideal A)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasLiftingProperty i ((underlying k).map
      (coinducedMap n (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)))) :=
  coinducedMap_lifts n _ (Ideal.Quotient.mkₐ_surjective k I) i

example (Q : AlgebraReplacementFunctor k) (X : SAlg k)
    (hw : ∀ {B C : CommAlgCat.{u} k} (p : B ⟶ C), Function.Surjective p.hom →
      AlgebraWeakEquivalence (coinducedMap (SimplexCategory.mk 0) p)) :
    let A := (Q.functor.obj X).obj (op (SimplexCategory.mk 0))
    Module.Flat A Ω[A⁄k] :=
  flat_of_coinducedMap_weak _ (Q.cofibrant X) hw
