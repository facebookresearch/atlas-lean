/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicRefinementExchange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

attribute [local instance] HasDerivedCategory.standard

-- The inverse is two-sided for the prescribed mate, without a RefinementExchange assumption.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X S : Scheme} {f : X ⟶ S} {c d : Compactification f} (r : Refinement c d)
    [(pushforward E c.openMap).IsRightAdjoint] [(pushforward E d.openMap).IsRightAdjoint]
    [(pushforward E r.map).IsRightAdjoint] [RingedRefinementPasting E r] [ModuleInjectives E]
    [PreservesFiniteLimits (pullback E c.openMap)] [PreservesFiniteLimits (pullback E d.openMap)]
    [PreservesFiniteLimits (pullback E r.map)] [(pullback E c.openMap).IsRightAdjoint]
    [(pullback E d.openMap).IsRightAdjoint] [PreservesFiniteLimits (extensionByZero E c.openMap)]
    [PreservesFiniteLimits (extensionByZero E d.openMap)] [OpenDerivedAdjunction E c.openMap]
    [OpenDerivedAdjunction E d.openMap] (K : Derived E X) :
    ∃ g : (derivedPullback E r.map).obj ((derivedExtensionByZero E c.openMap).obj K) ⟶
        (derivedExtensionByZero E d.openMap).obj K,
      extensionRefinementMap E r K ≫ g = 𝟙 _ ∧ g ≫ extensionRefinementMap E r K = 𝟙 _ := by
  have := refinementExchange E r
  exact ⟨inv (extensionRefinementMap E r K), IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
