/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationMap

/-!
# Original central localization map and scalar restriction tests

The original maps can connect three independent module universes. The unit
triangle uses genuine restriction of scalars from the actual noncommutative
localization ring. Its whole map is determined on original unit values.
-/

set_option autoImplicit false

open FGModuleCat

universe uR uM uN uP

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

example (f : M →ₗ[R] N) :
    (generalCentralLocalizationMap S f).restrictScalars R ∘ₗ generalCentralLocalizationUnit S =
      generalCentralLocalizationUnit S ∘ₗ f :=
  generalCentralLocalizationMap_unit_comp S f

example (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    generalCentralLocalizationMap S (g.comp f) =
      (generalCentralLocalizationMap S g).comp (generalCentralLocalizationMap S f) :=
  generalCentralLocalizationMap_comp S f g

example (f g : M →ₗ[R] N) :
    generalCentralLocalizationMapHom S (f + g) =
      generalCentralLocalizationMapHom S f + generalCentralLocalizationMapHom S g :=
  map_add (generalCentralLocalizationMapHom S) f g

example (f : M →ₗ[R] N)
    (g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S]
      GeneralCentralLocalization S N)
    (h : ∀ m : M, g (generalCentralLocalizationUnit S m) = generalCentralLocalizationUnit S (f m)) :
    g = generalCentralLocalizationMap S f :=
  generalCentralLocalizationMap_unique S f g h
