/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeToFiveMedianFloor
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count the votes at a fixed threshold. A mixture of 1/4 and 1 has the
-- same three-vote median reading as the homogeneous fair population but
-- lowers the five-vote reading, despite conditional iid sampling.
example :
    let win := fun (n : ℕ) (p : ℚ) => ∑ k∈range (n+1),
      if n<2*k then (Nat.choose n k:ℚ)*p^k*(1-p)^(n-k) else 0
    let mixed := fun n => (16/27)*win n (1/4)+(11/27)*win n 1
    mixed 3=win 3 (1/2) ∧ mixed 5=15/32 ∧ mixed 5<win 5 (1/2) := by
  norm_num [Finset.sum_range_succ,Nat.choose]
