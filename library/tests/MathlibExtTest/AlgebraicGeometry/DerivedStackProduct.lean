/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedStackProduct
import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.ProductMaps

/-!
# Tests for the native derived-stack product

The underlying stack functor is the literal product, and both projections of its self-diagonal
recover the identity. If both simplicial maps are weak equivalences, their product is a weak
equivalence without a fibrancy assumption. Two continuous maps from the unit interval into
the separate realizations pair to a continuous map with those projections.
-/

open CategoryTheory Limits MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k}

example (F G : DerivedStack Q) :
    (derived_stack_product k Q F G).stack.functor = (F.functor ⨯ G.functor) :=
  (derived_stack_product k Q F G).functor_eq

example (F : DerivedStack Q) :
    let M := derived_stack_product k Q F F
    (diagonal F M ≫ eqToHom M.functor_eq ≫ prod.fst = 𝟙 F.functor) ∧
      (diagonal F M ≫ eqToHom M.functor_eq ≫ prod.snd = 𝟙 F.functor) := by
  dsimp only
  simp [diagonal]

example {X Y Z W : SSet.{u}} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : WeakEquivalence (f ⊗ₘ g) :=
  SSet.weakEquivalence_tensorHom hf hg

open scoped Simplicial in
example {X Y : SSet.{u}} (p : C(unitInterval, |X|)) (q : C(unitInterval, |Y|)) :
    ∃ r : C(unitInterval, |X ⊗ Y|), ∀ t,
      CartesianMonoidalCategory.prodComparison SSet.toTop X Y (r t) = (p t, q t) := by
  refine ⟨⟨_, SSet.continuous_realizationProdPair p.continuous q.continuous⟩, fun t => ?_⟩
  exact Equiv.ofBijective_apply_symm_apply _ (SSet.bijective_realizationProdComparison X Y) _
