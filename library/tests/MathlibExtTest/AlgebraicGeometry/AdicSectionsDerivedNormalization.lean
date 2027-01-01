/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives
import MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward
import MathlibExt.AlgebraicGeometry.AdicSectionsDerivedNormalization

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicRingedSiteOperations AdicDerivedCompactSupports
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives
open MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

attribute [local instance] HasDerivedCategory.standard

-- The normalization determines the comparison: every normalized comparison is the constructed one.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] {X Y : Scheme}
    (p : X ⟶ Y) [ModuleInjectives E] [SectionsPushforwardNormalization E p]
    (c : SectionsDerivedNormalization E p) :
    c.comparison = (sectionsDerivedNormalization E p).comparison := by
  ext1
  refine Functor.rightDerived_ext _ (pushforward E p ⋙ sections E Y).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _ _ _ (NatTrans.ext (funext fun K ↦ ?_))
  exact (c.unit_normalization K).trans
    ((sectionsDerivedNormalization E p).unit_normalization K).symm

-- With enough injectives and the sections comparison constructed as well, `RΓ(Y, Rp_* -)` is
-- `RΓ(X, -)` for every topological commutative ring and every morphism of schemes.
noncomputable example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (p : X ⟶ Y) :
    letI := moduleInjectives E
    derivedPushforward E p ⋙ derivedSections E Y ≅ derivedSections E X :=
  letI := moduleInjectives E
  letI := sectionsPushforwardNormalization E p
  letI := sectionsDerivedNormalization E p
  sectionsDirectImageComparison E p
