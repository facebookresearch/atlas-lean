/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationNoetherian

/-!
# Original central localization ideal and Noetherianity tests

The actual numerator-preimage ideal dictionary is unconditional. The
target Noetherianity theorem uses the genuine original Noetherian ring.
-/

set_option autoImplicit false

open FGModuleCat

universe uR

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))

example (J : Ideal (GeneralCentralLocalizationRing S)) :
    (J.comap (generalCentralLocalizationRingMap S)).map (generalCentralLocalizationRingMap S) = J :=
  generalCentralLocalizationIdeal_map_comap S J

example [IsNoetherianRing R] : IsNoetherianRing (GeneralCentralLocalizationRing S) :=
  generalCentralLocalization_isNoetherianRing S
