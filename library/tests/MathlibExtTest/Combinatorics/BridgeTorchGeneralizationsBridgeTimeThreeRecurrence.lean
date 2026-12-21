/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BridgeTorchGeneralizationsBridgeTimeThreeRecurrence

/-! # Tests for the capacity-three six-step recurrence

The examples cover populations `13` through `18` and compose two recurrence steps.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Corollary 21 (`jis-2026-26.5.6-cor-21`).
-/

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsBridgeTimeThreeRecurrence

open MetaMathlibExt.BridgeTorchGeneralizations

example : bridgeTime 3 13 = bridgeTime 3 7 + 32 := by
  simpa using bridgeTime_three_recurrence 13 (by decide)

example : bridgeTime 3 14 = bridgeTime 3 8 + 34 := by
  simpa using bridgeTime_three_recurrence 14 (by decide)

example : bridgeTime 3 15 = bridgeTime 3 9 + 36 := by
  simpa using bridgeTime_three_recurrence 15 (by decide)

example : bridgeTime 3 16 = bridgeTime 3 10 + 38 := by
  simpa using bridgeTime_three_recurrence 16 (by decide)

example : bridgeTime 3 17 = bridgeTime 3 11 + 40 := by
  simpa using bridgeTime_three_recurrence 17 (by decide)

example : bridgeTime 3 18 = bridgeTime 3 12 + 42 := by
  simpa using bridgeTime_three_recurrence 18 (by decide)

example (n : ℕ) (hn : 7 ≤ n) :
    bridgeTime 3 (n + 12) = bridgeTime 3 n + 4 * n + 48 := by
  have hfirst := bridgeTime_three_recurrence (n + 6) (by omega)
  have hsecond := bridgeTime_three_recurrence (n + 12) (by omega)
  have hsub : n + 12 - 6 = n + 6 := by omega
  rw [hsub, hfirst, Nat.add_sub_cancel] at hsecond
  omega

end MathlibExtTest.Combinatorics.BridgeTorchGeneralizationsBridgeTimeThreeRecurrence
