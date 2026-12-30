/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityGlobalClosedPullbackLocalizedComp
import MathlibExt.AlgebraicGeometry.GlobalClosedPullbackLocalizedId

/-!
# Tests for lift independence and composition of global closed-form pullbacks

Any lift of a composite computes the composite of the pullbacks, pullbacks compose along three
maps, and the global closed forms of two models of one prestack are isomorphic after inverting
weak equivalences.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityGlobalClosedPullbackLocalizedComp

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
  {p : ℕ} {n : ℤ} {NC : NegativeCyclicDiagram D.functor (p : ℤ)} {W X Y Z : Prestack k}

example (f : X ⟶ Y) (g : Y ⟶ Z) (MX : GlobalFormModel D p n NC X)
    (MY : GlobalFormModel D p n NC Y) (MZ : GlobalFormModel D p n NC Z)
    (ℓ : reindex (f ≫ g) ⋙ MZ.closed.diagram ⟶ MX.closed.diagram)
    (hℓ : IsClosedPullbackLift (f ≫ g) MZ MX ℓ) :
    (spaceQ.{u}).map (globalClosedPullbackOf (f ≫ g) MZ MX ℓ) =
      (spaceQ.{u}).map (globalClosedPullback g MZ MY) ≫
        (spaceQ.{u}).map (globalClosedPullback f MY MX) :=
  (globalClosedPullbackOf_localized (f ≫ g) MZ MX hℓ (closedPullbackLift_spec _ _ _)).trans
    (globalClosedPullback_localized_comp f g MX MY MZ)

example (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (MW : GlobalFormModel D p n NC W)
    (MX : GlobalFormModel D p n NC X) (MY : GlobalFormModel D p n NC Y)
    (MZ : GlobalFormModel D p n NC Z) :
    (spaceQ.{u}).map (globalClosedPullback ((f ≫ g) ≫ h) MZ MW) =
      (spaceQ.{u}).map (globalClosedPullback h MZ MY) ≫
        (spaceQ.{u}).map (globalClosedPullback g MY MX) ≫
          (spaceQ.{u}).map (globalClosedPullback f MX MW) := by
  rw [globalClosedPullback_localized_comp (f ≫ g) h MW MY MZ,
    globalClosedPullback_localized_comp f g MW MX MY]

private theorem pullback_id_comp_pullback_id (M N : GlobalFormModel D p n NC X) :
    (spaceQ.{u}).map (globalClosedPullback (𝟙 X) M N) ≫
      (spaceQ.{u}).map (globalClosedPullback (𝟙 X) N M) = 𝟙 _ := by
  rw [← globalClosedPullback_localized_comp, Category.comp_id, globalClosedPullback_localized_id]

example (M N : GlobalFormModel D p n NC X) :
    IsIso ((spaceQ.{u}).map (globalClosedPullback (𝟙 X) M N)) :=
  ⟨_, pullback_id_comp_pullback_id M N, pullback_id_comp_pullback_id N M⟩

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityGlobalClosedPullbackLocalizedComp
