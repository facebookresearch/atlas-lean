/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationExact

/-!
# Independent-universe original central localization exactness tests

The same original maps retain all three short exactness conditions on
their native localized carriers over an arbitrary associative ring.
-/

set_option autoImplicit false

open FGModuleCat

universe uR uM uN uP

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

example (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (generalCentralLocalizationMap S f) ∧
      Function.Exact (generalCentralLocalizationMap S f) (generalCentralLocalizationMap S g) ∧
      Function.Surjective (generalCentralLocalizationMap S g) :=
  ⟨generalCentralLocalizationMap_injective S f hf,
    generalCentralLocalizationMap_exact S f g hfg,
    generalCentralLocalizationMap_surjective S g hg⟩
