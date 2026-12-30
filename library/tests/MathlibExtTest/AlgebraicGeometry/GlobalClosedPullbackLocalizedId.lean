/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GlobalClosedPullbackLocalizedId

/-!
# Identity pullback with a chosen or an arbitrary lift
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
  {p : ℕ} {n : ℤ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)} {X : Prestack k}
  (M : GlobalFormModel D p n NC X)

example : (spaceQ.{u}).map (globalClosedPullback (𝟙 X) M M) = 𝟙 _ :=
  globalClosedPullback_localized_id M

example (ℓ : reindex (𝟙 X) ⋙ M.closed.diagram ⟶ M.closed.diagram)
    (hℓ : IsClosedPullbackLift (𝟙 X) M M ℓ) :
    (spaceQ.{u}).map (globalClosedPullbackOf (𝟙 X) M M ℓ) =
      (spaceQ.{u}).map (globalClosedPullback (𝟙 X) M M) := by
  rw [globalClosedPullback_localized_id]
  exact localized_limit_id M.closed.diagram M.closed.map
    (fun j ↦ ⟨M.closed.mono j, M.closed.weak j⟩) M.closed.fibrant ℓ hℓ
