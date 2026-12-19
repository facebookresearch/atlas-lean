/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MarriageMarketEquilibrium
public import DomainsTest.Economics.AcceptanceCurse

/-!
# A trivial matching equilibrium in a market with linear signal densities

In the market of `DomainsTest.Economics.AcceptanceCurse`, let both sides accept only the top
signal, a null set. Against such a profile every accepted payoff is zero, so every policy earns
zero, and the pair is a matching equilibrium of `matchingEquilibriumSpecification`. It is
trivial, and, as the specification says, no pair of types marries.
-/

@[expose] public section

namespace DomainsTest.Economics.MarriageMarketEquilibrium

open MeasureTheory Set Domains.Economics.MarriageMarketWithNoisySignals
  DomainsTest.Economics.AcceptanceCurse WantedExt.Economics.MarriageMarketWithNoisySignals

theorem acceptedPayoff_above_one (β θ y : ℝ) :
    acceptedPayoff pop pop β (above 1) θ y = 0 := by
  have hnull : ∀ x, volume (acceptanceSet pop (above 1) x) = 0 := fun x => by
    refine measure_mono_null (t := {1}) (fun s hs => ?_) (measure_singleton 1)
    have h := hs.2
    simp only [above, decide_eq_true_eq] at h
    exact le_antisymm hs.1.2 h
  have h0 : ∀ x, partnerAcceptance pop (above 1) x y = 0 := fun x =>
    setIntegral_measure_zero _ (hnull x)
  simp [acceptedPayoff, h0]

-- Against the profile accepting only the top signal, every policy earns zero.
theorem expectedUtility_above_one (y : ℝ) (π : Policy) :
    expectedUtility pop pop (1 / 2) (above 1) y π = 0 := by
  have h : ∀ t, periodPayoff pop pop (1 / 2) (above 1) y π t = 0 := fun t => by
    simp [periodPayoff, acceptedPayoff_above_one]
  unfold expectedUtility
  simp only [h, tsum_zero]

theorem equilibrium_above_one :
    (matchingEquilibriumSpecification market).equilibrium (above 1) (above 1) := by
  rw [(matchingEquilibriumSpecification market).equilibrium_iff]
  constructor <;> refine ae_of_all _ fun z π _ => ?_ <;>
    exact (expectedUtility_above_one z π).trans (expectedUtility_above_one z _).symm |>.le

theorem isTrivial_above_one :
    IsTrivial market (matchingEquilibriumSpecification market).equilibrium (above 1) (above 1)
      (fun _ => 1) (fun _ => 1) :=
  ⟨equilibrium_above_one, isReservationProfile_above one_mem, isReservationProfile_above one_mem,
    fun _ _ => rfl, fun _ _ => rfl⟩

-- So, as the specification says of a trivial equilibrium, no pair of types marries.
example : ∀ x ∈ pop.types, ∀ y ∈ pop.types,
    marriageProbability market (above 1) (above 1) x y = 0 :=
  (matchingEquilibriumSpecification market).trivial_noMarriage _ _ _ _ isTrivial_above_one

-- The men's optimal values against the profile accepting only the top signal: the continuation
-- value is the supremum of what admissible policies earn, here zero.
example : ∀ y ∈ pop.types,
    ((matchingEquilibriumSpecification market).menValues (above 1)).continuation y = 0 := by
  intro y hy
  rw [((matchingEquilibriumSpecification market).menValues (above 1)).optimal_value y hy]
  have : {u : ℝ | ∃ π : Policy, Admissible π ∧
      u = expectedUtility market.women market.men market.discount (above 1) y π} = {0} := by
    ext u
    constructor
    · rintro ⟨π, -, rfl⟩
      exact expectedUtility_above_one y π
    · rintro rfl
      exact ⟨fun _ => false, fun _ => measurable_const, (expectedUtility_above_one y _).symm⟩
  rw [this, csSup_singleton]

end DomainsTest.Economics.MarriageMarketEquilibrium
