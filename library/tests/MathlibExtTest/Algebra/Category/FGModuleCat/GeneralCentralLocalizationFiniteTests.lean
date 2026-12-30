/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationFinite

/-!
# Original finite-generator localization tests

The original generating family and the independent module carrier
universe are retained in the actual localized finite module.
-/

set_option autoImplicit false

open FGModuleCat

universe uR uM

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {M : Type uM} [AddCommGroup M] [Module R M]

example (G : Set M) (hG : Submodule.span R G = ⊤) :
    Submodule.span (GeneralCentralLocalizationRing S) (generalCentralLocalizationUnit S '' G) =
      (⊤ : Submodule (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M)) :=
  generalCentralLocalization_span_unit_eq_top S G hG

example [Module.Finite R M] :
    Module.Finite (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M) :=
  inferInstance
