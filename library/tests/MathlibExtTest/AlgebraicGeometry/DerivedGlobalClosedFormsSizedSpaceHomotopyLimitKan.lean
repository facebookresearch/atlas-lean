/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedFormsSizedSpaceHomotopyLimitKan

/-!
# Horn filling for global form spaces
-/

open CategoryTheory MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
  {p : ℕ} {n : ℤ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)} {X : Prestack k}
  (M : GlobalFormModel D p n NC X)

example : SSet.KanComplex (globalForms M) :=
  sized_space_homotopy_limit_kan.{u, u + 1, u} _ _ M.ordinary

example (f : (Λ[2, 1] : SSet) ⟶ globalClosedForms M) :
    ∃ g : Δ[2] ⟶ globalClosedForms M, f = Λ[2, 1].ι ≫ g := by
  have : SSet.KanComplex (globalClosedForms M) :=
    sized_space_homotopy_limit_kan.{u, u + 1, u} _ _ M.closed
  exact SSet.KanComplex.hornFilling f
