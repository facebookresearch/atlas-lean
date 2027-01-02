/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.NerveBase

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

variable {C : Type 1} [Category.{1} C]

-- The universe of the coefficient base is higher than the nerve universe.
example {E : SSet.{2}} [Quasicategory E] (p : E ⟶ SSet.uliftFunctor.{2}.obj (nerve C))
    (x : E _⦋0⦌) : IsCocartesianEdge p (E.σ 0 x) :=
  isCocartesianEdge_identity p x

-- Extend two triangles meeting at an edge.
example (b t : Δ[2] ⟶ SSet.uliftFunctor.{2}.obj (nerve C))
    (h : stdSimplex.δ 0 ≫ t = firstEdge 0 ≫ b) :
    ∃ f : Δ[3] ⟶ SSet.uliftFunctor.{2}.obj (nerve C),
      stdSimplex.δ 0 ≫ f = b ∧ firstTriangle 0 ≫ f = t :=
  prepend_triangle b t h
