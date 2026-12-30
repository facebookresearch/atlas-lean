/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerInteroperability
public import MathlibExt.HomologicalAlgebra.RightDerivedCohomology

/-!
# Two constructions of the second Galois cohomology of the separable units

For a field $K$ such that the discrete modules over its absolute Galois group $G_K$ have enough
injectives, two constructions of $H^2(G_K, (K^{\mathrm{sep}})^\times)$ give isomorphic abelian
groups: the degree-two cohomology of the total right derived functor of $G_K$-invariants, and the
second right derived functor of $G_K$-invariants, computed by injective resolutions.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open CategoryTheory DiscreteGModules
open _root_.AlgebraicGeometry.BrauerInteroperability
open MathlibExt.HomologicalAlgebra.RightDerivedCohomology

attribute [local instance] HasDerivedCategory.standard

/-- For a field $K$ such that the category of discrete modules over its absolute Galois group
$G_K$ has enough injectives: an isomorphism of abelian groups between two constructions of
$H^2(G_K, (K^{\mathrm{sep}})^\times)$ (`InjectiveRealizationComparison`), from the degree-two
cohomology of the total right derived functor of $G_K$-invariants on the bounded below derived
category (`AxiomDerivedH2`) to the second right derived functor of $G_K$-invariants computed by
injective resolutions (`DerivedH2`), both applied to the units of the separable closure. -/
@[nolint defsWithUnderscore]
def source_injective_realization (K : Type) [Field K]
    [EnoughInjectives (ContinuousGModule.{0, 0} (Field.absoluteGaloisGroup K))] :
    InjectiveRealizationComparison K :=
  (derivedCohomologyIso (invariantsFunctor (Field.absoluteGaloisGroup K)) (unitsGModule K)
    2).addCommGroupIsoToAddEquiv

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
