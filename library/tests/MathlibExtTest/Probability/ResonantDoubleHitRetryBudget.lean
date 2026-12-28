/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResonantDoubleHitRetryBudget
import Mathlib.Tactic

/-! # Late changes in the preferred retry at a double-hit deadline

Vadhan reduces failure by making fresh attempts. This allocation decision seeks one success on
each of two arms and compares only the last available attempt.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2.3, pp. 22–23)][vadhan2012pseudorandomness]. -/

namespace ResonantDoubleHitRetryBudgetTest
open MathlibExt.Probability.ResonantDoubleHitRetryBudget

example : gain (1/2) 1 2 = 33/8192 := by norm_num [gain]

end ResonantDoubleHitRetryBudgetTest
