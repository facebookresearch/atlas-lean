/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryRingMonoidConstruction
public import MathlibExt.AlgebraicGeometry.PulledRingComplexScalars

/-!
# The β-ring of an inverse-image ring sheaf

Let `f : Y ⟶ X` be continuous and let `R` have a β-ring source on `X`. Suppose both spaces have
sheafification for presheaves of complex vector spaces and compact-sheaf and ind-sheaf contexts.
The inverse-image ring sheaf on `Y` then has a β-ring source with the pulled-back constants.
Its monoid uses the sheafified tensor on `Y`, not a monoidal structure on the inverse-image functor.

## References

* [A. D’Agnolo and M. Kashiwara, *Riemann-Hilbert correspondence for holonomic D-modules*
  (§2.2)][dagnoloKashiwara2016RiemannHilbert] (not read; unverified).
* [M. Kashiwara and P. Schapira, *Sheaves on Manifolds*
  (§2.3)][kashiwaraSchapira1990Sheaves] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts PulledBetaRingModels

/-- The pulled-back ring sheaf carries the β-ring structure whose constants are the pulled-back
constants. -/
@[instance_reducible, nolint defsWithUnderscore]
public def actual_pulled_beta_ring {X Y : TopCat.{0}} (f : Y ⟶ X)
    (R : TopCat.Sheaf RingCat.{0} X)
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)] [CompactSheafSource ℂ X]
    [IndSpaceSource X] [BetaRingSource X R]
    [HasSheafify (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)] [CompactSheafSource ℂ Y]
    [IndSpaceSource Y] :
  PulledBetaRingSource f R :=
  let scalars := pullbackComplexScalars f R
  letI algebras : RingedComplexCoefficientModels.ComplexRingSheafSource Y (pullbackRing f R) :=
    scalars.val
  let ringData := BetaDifferentialRingModels.ordinaryRingMonoidData (pullbackRing f R)
  { source := { complex := algebras, coefficient := ringData.1, monoid := ringData.2 }
    constants := scalars.property }

end WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests
