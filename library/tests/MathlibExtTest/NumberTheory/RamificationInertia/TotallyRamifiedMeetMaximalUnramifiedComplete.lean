/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.TotallyRamifiedMeetMaximalUnramifiedComplete

/-!
# Tests for totally ramified extensions meeting the maximal unramified one over a complete base

Over a complete discrete valuation ring, an element of a totally ramified finite subextension of a
separable closure lying in the maximal unramified subextension comes from the base, and a totally
ramified finite subextension meets each finite unramified one in the base.
-/

open IsLocalRing IntermediateField

variable {A K Ks : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]
  [Field K] [Field Ks] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ks] [IsSepClosure K Ks] [Algebra A Ks] [IsScalarTower A K Ks]

/-- An element of a totally ramified `L` in the maximal unramified subextension lies in `K`. -/
example {L : IntermediateField K Ks} [FiniteDimensional K L]
    (hL : letI : IsLocalRing (integralClosure A L) :=
        IsIntegralClosure.isLocalRing_of_isAdicComplete A K L (integralClosure A L)
      (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L) {x : Ks}
    (hxL : x ∈ L) (hxU : x ∈ maximalUnramifiedSubextension A K Ks) :
    x ∈ (⊥ : IntermediateField K Ks) := by
  rw [← inf_maximalUnramifiedSubextension_eq_bot_of_isAdicComplete hL]
  exact ⟨hxL, hxU⟩

/-- A totally ramified `L` meets every finite unramified `E` in `K`. -/
example {L E : IntermediateField K Ks} [FiniteDimensional K L]
    (hL : letI : IsLocalRing (integralClosure A L) :=
        IsIntegralClosure.isLocalRing_of_isAdicComplete A K L (integralClosure A L)
      (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L)
    (hE : IsFiniteUnramified A E) : L ⊓ E = ⊥ :=
  le_bot_iff.mp <| (inf_le_inf_left L (le_maximalUnramifiedSubextension hE)).trans
    (inf_maximalUnramifiedSubextension_eq_bot_of_isAdicComplete hL).le
