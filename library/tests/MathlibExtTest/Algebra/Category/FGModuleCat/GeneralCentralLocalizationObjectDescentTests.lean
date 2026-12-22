/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationObjectDescent

/-!
# Original finite-span localized-module descent tests

The target module keeps its own carrier universe and its original action.
The original finite source is an actual R-submodule of that target carrier,
and the native localized source has the full ring/module maximum universe.
-/

set_option autoImplicit false

noncomputable section

open FGModuleCat

universe uR uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

example (G : Set N) (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    GeneralCentralLocalization S (Submodule.span R G) ≃ₗ[GeneralCentralLocalizationRing S] N :=
  generalCentralLocalizationSpanEquiv S G hG

example (G : Set N) (hG : Submodule.span (GeneralCentralLocalizationRing S) G = ⊤) :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (m : Submodule.span R G) (s : generalCentralLocalizationDenominators S),
      generalCentralLocalizationSpanEquiv S G hG (m /ₒ s) =
        (OreLocalization.numeratorUnit s)⁻¹ • (m : N) :=
  generalCentralLocalizationSpanEquiv_oreDiv S G hG

example [Module.Finite (GeneralCentralLocalizationRing S) N] :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∃ P : Submodule R N, Module.Finite R P ∧
      Nonempty (GeneralCentralLocalization S P ≃ₗ[GeneralCentralLocalizationRing S] N) :=
  generalCentralLocalization_exists_finite_span S
