/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchGeneralizationsBridgeTimeTwoLeastTripsOfFastest
import Mathlib.Tactic.NormNum

/-! # Tests for the fewest crossings of the fastest person

Attainment and universal lower bounds are checked for even and odd populations.
A four-person example checks that another optimal schedule can have a larger count.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 6 (`jis-2026-26.5.6-prop-6`).
-/

namespace MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsBridgeTimeTwoLeastTripsOfFastest

open MetaMathlibExt.BridgeTorchGeneralizations

example : ∃ σ, IsBridgeSchedule 2 4 σ ∧ scheduleCost σ = bridgeTime 2 4 ∧
    σ.countP (fun A => decide (1 ∈ A)) = 3 := by
  simpa using (bridgeTime_two_least_trips_of_fastest 4 (by decide)).1

example (σ : List (Finset ℕ)) (hσ : IsBridgeSchedule 2 4 σ)
    (hcost : scheduleCost σ = bridgeTime 2 4) :
    3 ≤ σ.countP (fun A => decide (1 ∈ A)) := by
  exact (bridgeTime_two_least_trips_of_fastest 4 (by decide)).2 ⟨σ, hσ, hcost, rfl⟩

example : ∃ σ, IsBridgeSchedule 2 5 σ ∧ scheduleCost σ = bridgeTime 2 5 ∧
    σ.countP (fun A => decide (1 ∈ A)) = 5 := by
  simpa using (bridgeTime_two_least_trips_of_fastest 5 (by decide)).1

example (σ : List (Finset ℕ)) (hσ : IsBridgeSchedule 2 5 σ)
    (hcost : scheduleCost σ = bridgeTime 2 5) :
    5 ≤ σ.countP (fun A => decide (1 ∈ A)) := by
  exact (bridgeTime_two_least_trips_of_fastest 5 (by decide)).2 ⟨σ, hσ, hcost, rfl⟩

example : IsBridgeSchedule 2 4 [{1, 2}, {1}, {1, 3}, {1}, {1, 4}] ∧
    scheduleCost [{1, 2}, {1}, {1, 3}, {1}, {1, 4}] = bridgeTime 2 4 ∧
    ([{1, 2}, {1}, {1, 3}, {1}, {1, 4}] : List (Finset ℕ)).countP
      (fun A => decide (1 ∈ A)) = 5 := by
  refine ⟨by unfold IsBridgeSchedule; decide, ?_, by decide⟩
  have h := bridgeTime_two_closed_form 4 (by decide)
  norm_num at h
  change 11 = bridgeTime 2 4
  exact_mod_cast h.symm

example : ∃ σ, IsBridgeSchedule 2 1 σ ∧ scheduleCost σ = bridgeTime 2 1 ∧
    σ.countP (fun A => decide (1 ∈ A)) = 1 := by
  simpa using (bridgeTime_two_least_trips_of_fastest 1 (by decide)).1

end MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsBridgeTimeTwoLeastTripsOfFastest
