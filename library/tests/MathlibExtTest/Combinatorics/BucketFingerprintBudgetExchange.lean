/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BucketFingerprintBudgetExchange
import Mathlib.Tactic

/-! # Bit budgets for bucket fingerprints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses finite hash values to control collisions. The model here charges one independent fingerprint comparison per exposed query and treats the total number of stored bits as fixed. -/

open MathlibExt.Combinatorics.BucketFingerprintBudgetExchange
namespace BucketFingerprintBudgetExchangeTest
-- With exposures eight and one and a two-bit budget, assigning both to the heavier
-- class costs three. Giving one to each costs four and a half.
private def w (i : Bool) : ℝ := if i then 8 else 1
example : cost w (fun i ↦ if i then 2 else 0)=3 ∧ cost w (fun _ ↦ 1)=9/2 := by
  norm_num [cost,w,Fintype.sum_bool]
end BucketFingerprintBudgetExchangeTest
