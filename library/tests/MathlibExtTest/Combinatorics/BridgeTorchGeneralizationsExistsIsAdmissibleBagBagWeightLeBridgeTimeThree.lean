/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchGeneralizationsExistsIsAdmissibleBagBagWeightLeBridgeTimeThree
import MathlibExt.Combinatorics.BridgeTorchThreeInitialValues

/-! # Tests for admissible bags bounded by the optimal crossing time

The existence theorem gives bounds for zero people and for the nontrivial odd
and even instances with five and six people.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 14, consequence.
-/

namespace MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsExistsIsAdmissibleBagBagWeightLeBridgeTimeThree

open MetaMathlibExt.BridgeTorchGeneralizations

example : ∃ F, IsAdmissibleBag 0 F ∧ bagWeight 0 F ≤ bridgeTime 3 0 := by
  exact exists_isAdmissibleBag_bagWeight_le_bridgeTime_three 0

example : ∃ F, IsAdmissibleBag 5 F ∧ bagWeight 5 F ≤ 9 := by
  simpa only [bridgeTime_three_initial_values.2.2.2.2.1, Nat.cast_ofNat] using
    exists_isAdmissibleBag_bagWeight_le_bridgeTime_three 5

example : ∃ F, IsAdmissibleBag 6 F ∧ bagWeight 6 F ≤ 14 := by
  simpa only [bridgeTime_three_initial_values.2.2.2.2.2, Nat.cast_ofNat] using
    exists_isAdmissibleBag_bagWeight_le_bridgeTime_three 6

end MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsExistsIsAdmissibleBagBagWeightLeBridgeTimeThree
