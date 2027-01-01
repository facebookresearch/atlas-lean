/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerInjectiveRealization
import MathlibExt.RepresentationTheory.Continuous.EnoughInjectives

/-!
# Two constructions of the second Galois cohomology of the separable units

Every field satisfies the enough-injectives hypothesis, so the comparison exists for every field.
It sends a class to its image under the general comparison between the cohomology of total right
derived functors and classical right derived functors. Through an injective resolution of the
separable units, it computes the total derived invariants in degree two as the cohomology of the
invariants of the resolution.
-/

noncomputable section

open CategoryTheory DiscreteGModules
open AlgebraicGeometry.BrauerInteroperability
open MathlibExt.HomologicalAlgebra.RightDerivedCohomology
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

namespace MathlibExtTest.BrauerInjectiveRealization

attribute [local instance] HasDerivedCategory.standard

example (K : Type) [Field K] : AxiomDerivedH2 K ≃+ DerivedH2 K :=
  source_injective_realization K

example (K : Type) [Field K]
    [EnoughInjectives (ContinuousGModule.{0, 0} (Field.absoluteGaloisGroup K))]
    (x : AxiomDerivedH2 K) :
    source_injective_realization K x =
      (derivedCohomologyIso (invariantsFunctor (Field.absoluteGaloisGroup K))
        (unitsGModule K) 2).hom x :=
  rfl

example (K : Type) [Field K] (I : InjectiveResolution (unitsGModule K)) :
    AxiomDerivedH2 K ≃+
      (((invariantsFunctor (Field.absoluteGaloisGroup K)).mapHomologicalComplex (.up ℕ)).obj
        I.cocomplex).homology 2 :=
  (source_injective_realization K).trans
    (I.isoRightDerivedObj (invariantsFunctor (Field.absoluteGaloisGroup K))
      2).addCommGroupIsoToAddEquiv

end MathlibExtTest.BrauerInjectiveRealization
