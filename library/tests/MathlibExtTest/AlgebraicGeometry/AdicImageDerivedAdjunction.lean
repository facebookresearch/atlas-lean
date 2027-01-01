/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicImageDerivedAdjunction
import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives

/-!
# The derived image adjunction at the generic point of `Spec ℤ`

For `Spec ℚ ⟶ Spec ℤ` with integral coefficients, assume inverse image exists and preserves finite
limits. The theorem for continuous coefficient modules supplies enough injectives. On the
coefficient sheaf in degree zero over `Spec ℤ`, check the three factors of the unit: the localized
degreewise unit, the direct-image comparison, and the derived direct image of the inverse-image
comparison. Check the left triangle with this unit over `Spec ℤ` and the right triangle on the
coefficient sheaf in degree zero over `Spec ℚ`.
-/

noncomputable section

namespace AdicImageDerivedAdjunctionTest

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

attribute [local instance] HasDerivedCategory.standard moduleInjectives

/-- The morphism from the generic point of `Spec ℤ` used in the unit and triangle tests. -/
public abbrev genericPoint : Spec (.of ℚ) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

variable [(pushforward ℤ genericPoint).IsRightAdjoint]
    [Limits.PreservesFiniteLimits (pullback ℤ genericPoint)]

private abbrev integralComplex := singleCochain ℤ (ringUnit ℤ (Spec (.of ℤ)))

-- Check all three factors of the unit on the coefficient sheaf in degree zero.
example : (imageDerivedAdjunction ℤ genericPoint).adjunction.unit.app
      (derivedUnit ℤ (Spec (.of ℤ))) =
    DerivedCategory.Plus.Q.map
      ((pullbackPushforwardAdjunction ℤ genericPoint).unit.mapCochainComplexPlus.app
        integralComplex) ≫
    (pushforward ℤ genericPoint).rightDerivedFunctorPlusUnit.app
      ((pullback ℤ genericPoint).mapCochainComplexPlus.obj integralComplex) ≫
    (derivedPushforward ℤ genericPoint).map
      ((pullback ℤ genericPoint).rightDerivedFunctorPlusUnit.app integralComplex) :=
  (imageDerivedAdjunction ℤ genericPoint).unit_normalization integralComplex

-- The prescribed unit, not merely an unspecified adjunction unit, satisfies the left triangle.
example : (derivedPullback ℤ genericPoint).map
      (normalizedImageUnit ℤ genericPoint integralComplex) ≫
      (imageDerivedAdjunction ℤ genericPoint).adjunction.counit.app
        ((derivedPullback ℤ genericPoint).obj (derivedUnit ℤ (Spec (.of ℤ)))) = 𝟙 _ := by
  rw [← (imageDerivedAdjunction ℤ genericPoint).unit_normalization]
  exact (imageDerivedAdjunction ℤ genericPoint).adjunction.left_triangle_components _

example : (imageDerivedAdjunction ℤ genericPoint).adjunction.unit.app
      ((derivedPushforward ℤ genericPoint).obj (derivedUnit ℤ (Spec (.of ℚ)))) ≫
    (derivedPushforward ℤ genericPoint).map
      ((imageDerivedAdjunction ℤ genericPoint).adjunction.counit.app
        (derivedUnit ℤ (Spec (.of ℚ)))) = 𝟙 _ :=
  (imageDerivedAdjunction ℤ genericPoint).adjunction.right_triangle_components _

end AdicImageDerivedAdjunctionTest
