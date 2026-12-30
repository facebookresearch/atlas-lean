/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackCoherence

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources

noncomputable section

attribute [local instance] HasDerivedCategory.standard

local instance instPullbacks : HasDerivedPullbacks.{0} where
  hasLeftDerivedFunctor {X Y} f := (actual_scheme_derived_pullback Y X f).hasLeftDerived

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (P : Cochains Z)

-- No flatness hypothesis on either morphism is needed.
example : IsIso ((derivedPullbackCounit f).app
    (pulledComplex g ((locallySemifree Z).obj P))) :=
  isIso_derivedPullbackCounit_of_stalkwiseKProjective f
    ((stalkwiseKProjective_locallySemifree P).pullback g)

-- The comparison is normalized on the original complex, not just its replacement.
example : (derivedPullbackCoherence.composition f g).comparison.hom.app
      (DerivedCategory.Q.obj P) ≫ (derivedPullbackCounit (f ≫ g)).app P =
    (derivedPullback f).map ((derivedPullbackCounit g).app P) ≫
      (derivedPullbackCounit f).app (pulledComplex g P) ≫
      DerivedCategory.Q.map (compositionComplexIso f g P).hom :=
  (derivedPullbackCoherence.composition f g).normalization P
