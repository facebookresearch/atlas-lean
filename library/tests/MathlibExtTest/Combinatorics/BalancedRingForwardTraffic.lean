/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedRingForwardTraffic
import Mathlib.Tactic

/-! # Minimum forward traffic on a balanced ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, finite hash tables, pp. 66–67. Vadhan motivates static hashed addresses. This aggregate model prescribes balanced input and output occupancy, permits wraparound, and charges for each forwarded item crossing a bucket boundary. -/

open MathlibExt.Combinatorics.BalancedRingForwardTraffic
namespace BalancedRingForwardTrafficTest
-- Drift -2,+2 balances in two buckets. Before adding the minimal entry traffic of
-- two, the second boundary has negative net load; the optimum leaves it at zero.
private def d (i : ℕ) : ℤ := if i=0 then -2 else 2
example : netSum d 0=0 ∧ netSum d 1= -2 ∧ netSum d 2=0 := by decide +kernel
end BalancedRingForwardTrafficTest
