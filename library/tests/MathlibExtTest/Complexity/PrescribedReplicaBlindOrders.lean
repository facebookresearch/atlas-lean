/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrescribedReplicaBlindOrders
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two 27-cell laws, in units of 1/60. They agree for triples but the more
-- collision-prone law for pairs becomes the less collision-prone law for quadruples.
example :
    let A := fun k : ℕ => (8/60:ℚ)^k+26*(2/60:ℚ)^k
    let B := fun k : ℕ => 11*(4/60:ℚ)^k+16*(1/60:ℚ)^k
    A 0=B 0 ∧ A 1=1 ∧ B 1=1 ∧ A 2<B 2 ∧ A 3=B 3 ∧ A 4>B 4 := by
  intro A B; norm_num [A,B]
