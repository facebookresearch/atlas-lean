/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationBasic
import Mathlib.Data.Matrix.Mul

/-!
# General central localization carrier and unit tests

The raw carriers retain independent ring and module universes. Matrix rings
exercise the associative ring interface without a commutative ring assumption.
The unit denominator set retains every original element, including over the
zero ring, and actual ring restriction retains the native module action.
-/

set_option autoImplicit false

open FGModuleCat

universe uR uM

namespace FGModuleCat.GeneralCentralLocalizationTests

section IndependentUniverses

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
  (M : Type uM) [AddCommGroup M] [Module R M]

example : Ring (GeneralCentralLocalizationRing S) := inferInstance

example : Module (GeneralCentralLocalizationRing S) (GeneralCentralLocalization S M) := inferInstance

example (r : R) (m : GeneralCentralLocalization S M) :
    generalCentralLocalizationRingMap S r • m = r • m :=
  generalCentralLocalizationRingMap_smul S r m

example : Function.Injective (generalCentralLocalizationUnit (⊥ : Submonoid (Subring.center R))
    (M := M)) := by
  intro m n h
  obtain ⟨s, hs⟩ := (generalCentralLocalizationUnit_eq_iff _ m n).mp h
  have hs1 : s.val = 1 := Submonoid.mem_bot.mp s.property
  simpa only [hs1, Subring.coe_one, one_smul] using hs

end IndependentUniverses

section MatrixRing

abbrev TestRing := Matrix (Fin 2) (Fin 2) ℤ

example (S : Submonoid (Subring.center TestRing)) :
    TestRing →+* GeneralCentralLocalizationRing S := generalCentralLocalizationRingMap S

example (S : Submonoid (Subring.center TestRing)) (m : TestRing) :
    generalCentralLocalizationUnit S m = 0 ↔ ∃ s : S, (s.val : TestRing) • m = 0 :=
  generalCentralLocalizationUnit_eq_zero_iff S m

end MatrixRing

end FGModuleCat.GeneralCentralLocalizationTests
