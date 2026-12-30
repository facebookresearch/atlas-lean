/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.AdjunctionPlus
public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

/-!
# Derived inverse and direct image for continuous coefficients

Assume the coefficient-module categories have enough injectives (`ModuleInjectives E`).
If inverse image along a morphism of schemes exists and is exact, its right derived functor is left
adjoint to derived direct image on bounded-below complexes. On a complex, the unit is the localized
degreewise unit followed by the two derived comparisons.

## References

* [The Stacks Project Authors, *The Stacks Project*
  (Tag 07A6)][stacks-project] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

attribute [local instance] HasDerivedCategory.standard

/-- The derived adjunction between inverse and direct image. -/
@[instance_reducible]
public def imageDerivedAdjunction (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X Y : Scheme} (f : X ⟶ Y) [(pushforward E f).IsRightAdjoint]
    [PreservesFiniteLimits (pullback E f)] [ModuleInjectives E] :
    ImageDerivedAdjunction E f :=
  letI _unitIso : IsIso (pullback E f).rightDerivedFunctorPlusUnit := NatIso.isIso_of_isIso_app _
  let derived := (pullbackPushforwardAdjunction E f).rightDerivedFunctorPlusWithUnit
  ⟨derived.1, derived.2⟩

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
