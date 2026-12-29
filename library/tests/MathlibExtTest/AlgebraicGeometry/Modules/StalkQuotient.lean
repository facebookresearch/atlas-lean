/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.StalkQuotient

/-!
# The unit for a vanishing stalk ideal

Check invertibility of the unit at a point where the stalk map
of the closed immersion is injective.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules

universe u

example {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (x : X)
    (h : Function.Injective (f.stalkMap x).hom) (M : Y.Modules) :
    IsIso ((stalk (f x)).map ((pullbackPushforwardAdjunction f).unit.app M)) := by
  obtain ⟨hs, hk⟩ := surjective_ker_pullback_unit x f M
  rw [(RingHom.injective_iff_ker_eq_bot _).mp h, Submodule.bot_smul] at hk
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨LinearMap.ker_eq_bot.mp hk, hs⟩
