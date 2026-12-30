/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicOpenDerivedAdjunction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

attribute [local instance] HasDerivedCategory.standard

-- The transpose out of a derived extension uses the prescribed unit on complexes.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j] [(pushforward E j).IsRightAdjoint]
    [(pullback E j).IsRightAdjoint] [ModuleInjectives E]
    [PreservesFiniteLimits (extensionByZero E j)] [PreservesFiniteLimits (pullback E j)]
    (K : Cochains E X) (L : Derived E Y)
    (f : (derivedExtensionByZero E j).obj (DerivedCategory.Plus.Q.obj K) ⟶ L) :
    (openDerivedAdjunction E j).adjunction.homEquiv _ _ f =
      normalizedExtensionUnit E j K ≫ (derivedPullback E j).map f := by
  rw [Adjunction.homEquiv_apply, (openDerivedAdjunction E j).unit_normalization]
