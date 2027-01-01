/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedAdjunction

/-!
# Tests for the pro-étale derived adjunction

We check transposition on bounded-below complexes of pro-étale sheaves of `R`-modules
and both triangle identities for the scheme morphism `Spec ℚ ⟶ Spec ℤ`.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicDerivedContracts
open WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted

attribute [local instance] HasDerivedCategory.standard

-- Transposition starts with the prescribed cochain unit, without an injectivity hypothesis.
example (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) (K : Cochains R X)
    (B : Derived R Y) (g : (derivedPullback R f).obj (DerivedCategory.Plus.Q.obj K) ⟶ B) :
    (derivedAdjunction R f).adjunction.homEquiv _ _ g =
      normalizedDerivedUnit R f K ≫ (derivedPushforward R f).map g := by
  rw [Adjunction.homEquiv_unit, (derivedAdjunction R f).unit_normalization]

-- Over the generic point of Spec ℤ, the normalized unit and the counit give the identity.
private noncomputable abbrev ratToIntSpec : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))

example (K : Cochains ℤ (Spec (CommRingCat.of ℤ))) :
    (derivedPullback ℤ ratToIntSpec).map (normalizedDerivedUnit ℤ ratToIntSpec K) ≫
      (derivedAdjunction ℤ ratToIntSpec).adjunction.counit.app
        ((derivedPullback ℤ ratToIntSpec).obj (DerivedCategory.Plus.Q.obj K)) = 𝟙 _ := by
  rw [← (derivedAdjunction ℤ ratToIntSpec).unit_normalization K]
  exact (derivedAdjunction ℤ ratToIntSpec).adjunction.left_triangle_components _

-- In the opposite direction, transposing the counit recovers the identity of the direct image.
example (B : Derived ℤ (Spec (CommRingCat.of ℚ))) :
    let a := (derivedAdjunction ℤ ratToIntSpec).adjunction
    a.homEquiv _ B (a.counit.app B) = 𝟙 _ := by
  exact (derivedAdjunction ℤ ratToIntSpec).adjunction.right_triangle_components B
