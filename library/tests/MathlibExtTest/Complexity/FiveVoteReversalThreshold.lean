/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveVoteReversalThreshold
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- In four sevenths of cases the voters succeed conditionally independently, each with probability
-- 1/4; otherwise all succeed. Enumerate actual binomial majority probabilities.
example :
    let win := fun n : ℕ => (4/7:ℚ)*(∑ j∈(range (n+1)).filter (fun j => n<2*j),
      (n.choose j:ℚ)*(1/4)^j*(3/4)^(n-j))+3/7
    win 1>1/2 ∧ win 3>1/2 ∧ win 5<1/2 := by
  norm_num [Finset.sum_filter,sum_range_succ,Nat.choose]
