/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DuelAddressMarginalIdentification
import Mathlib.Tactic

/-! # Identification of priorities in two-address routing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash addresses in finite tables, pp. 66–67. Vadhan discusses finite bucket assignments. The two-address weighted routing protocol and its inverse from winner marginals are proved here. -/

open MathlibExt.Combinatorics.DuelAddressMarginalIdentification
namespace DuelAddressMarginalIdentificationTest
-- With two buckets and only cross proposals of unit weight, 3-to-1 priorities give three quarters
-- to true.
example : wins (fun i j : Bool ↦ if i=j then 0 else 1) (fun i ↦ if i then 3 else 1) true=3/4 := by
  norm_num [wins,Fintype.sum_bool]
end DuelAddressMarginalIdentificationTest
