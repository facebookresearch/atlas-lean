/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedStackCotensorPath

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open SSet.IntervalCylinder
open scoped Simplicial

universe u

variable (k : Type u) [CommRing k] (Q : AlgebraReplacementFunctor k) (G : DerivedStack Q)

-- The path object uses the original functor, with its original action on maps.
example : (derived_stack_natural_path k Q G).P = G.functor ⋙ ihom Δ[1] := rfl

-- The natural model specializes to the Kan path model at every algebra.
example (A : SAlg k) : (derived_stack_natural_path k Q G).component A =
    @simplicial_kan_path_model (G.functor.obj A) (G.kan A) := rfl

-- Evaluate both ends of a constant path through the public component construction.
example (A : SAlg k) :
    let P := (derived_stack_natural_path k Q G).component A
    P.ι ≫ prod.lift P.p₀ P.p₁ = prod.lift (𝟙 _) (𝟙 _) := by
  intro P
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, P.ι_p₀]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, P.ι_p₁]

-- Check the diagram lifting conclusion with the literal evaluations.
example : IsInjectiveFibration
    (prod.lift (intervalEndpoint G.functor 0) (intervalEndpoint G.functor 1)) :=
  (derived_stack_natural_path k Q G).injective_fibration
