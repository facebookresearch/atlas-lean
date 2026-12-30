/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationLift

/-!
# Actual localized-ring target and universal-lift tests

The source and target carriers are independent. The target's original
restriction is the actual `Module.compHom` action along the original map.
The unique lift retains the native numerator-unit inverse and full unit triangle.
-/

set_option autoImplicit false

open FGModuleCat

universe uR uM uN

namespace FGModuleCat.GeneralCentralLocalizationLiftTests

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

example (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationLiftSemilinear S f (m /ₒ s) =
      (OreLocalization.numeratorUnit s)⁻¹ • f m :=
  generalCentralLocalizationLiftSemilinear_oreDiv_unit S f m s

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N) (m : M),
      generalCentralLocalizationLift S f (generalCentralLocalizationUnit S m) = f m :=
  generalCentralLocalizationLift_unit S

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    letI : IsScalarTower R (GeneralCentralLocalizationRing S) N :=
      generalCentralLocalizationRestrictScalarTower S
    ∀ f : M →ₗ[R] N, (generalCentralLocalizationLift S f).restrictScalars R ∘ₗ
      generalCentralLocalizationUnit S = f :=
  generalCentralLocalizationLift_unit_comp S

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N)
      (g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N),
      (∀ m : M, g (generalCentralLocalizationUnit S m) = f m) →
        g = generalCentralLocalizationLift S f :=
  generalCentralLocalizationLift_unique S

end FGModuleCat.GeneralCentralLocalizationLiftTests
