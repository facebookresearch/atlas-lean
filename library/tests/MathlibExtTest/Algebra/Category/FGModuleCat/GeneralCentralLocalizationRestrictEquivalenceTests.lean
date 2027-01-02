/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationRestrictEquivalence

/-!
# Native restriction equivalence and original unit tests

The actual input module keeps its independent universe, and the native
localization has its ring/module maximum universe. Both full round trips
retain the original unit and actual inverse-denominator identity lift.
-/

set_option autoImplicit false

noncomputable section

open FGModuleCat

universe uR uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    GeneralCentralLocalization S N ≃ₗ[GeneralCentralLocalizationRing S] N :=
  generalCentralLocalizationRestrictEquiv S

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ n : N, generalCentralLocalizationRestrictEquiv S (generalCentralLocalizationUnit S n) = n :=
  generalCentralLocalizationRestrictEquiv_unit S

example :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ x : GeneralCentralLocalization S N,
      generalCentralLocalizationUnit S (generalCentralLocalizationRestrictEquiv S x) = x :=
  generalCentralLocalizationRestrictEquiv_unit_apply S
