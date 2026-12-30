/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Tests: regular local rings are Cohen–Macaulay
-/

open IsLocalRing

namespace MathlibExtTest.RingTheory.RegularLocalRing.CohenMacaulay

/-- The depth of a regular local ring is its Krull dimension. -/
example (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R :=
  IsRegularLocalRing.depth_eq_ringKrullDim R

/-- The local rings of a regular ring are Cohen–Macaulay. -/
example (R : Type*) [CommRing R] [IsRegularRing R] (p : Ideal R) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :
      WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p) :=
  IsRegularLocalRing.depth_eq_ringKrullDim _

/-- The depth of a regular local ring is the least number of generators of its maximal ideal. -/
example (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsLocalRing.depth (ModuleCat.of R R) = (maximalIdeal R).spanFinrank :=
  WithBot.coe_injective <| (IsRegularLocalRing.depth_eq_ringKrullDim R).trans
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm

/-- A field has depth zero. -/
example (K : Type*) [Field K] : IsLocalRing.depth (ModuleCat.of K K) = 0 := by
  have h := (IsRegularLocalRing.depth_eq_ringKrullDim K).trans
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  rw [maximalIdeal_eq_bot, Submodule.spanFinrank_bot] at h
  exact_mod_cast h

end MathlibExtTest.RingTheory.RegularLocalRing.CohenMacaulay
