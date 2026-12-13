/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CensoredJointCompletionRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Distinct clocks and efficiencies can fit the first two readings: both products
-- (1+x)(1+y) are 2. The third reading distinguishes these genuinely different pairs.
example :
    let F := fun (x y g : ℚ) (n : ℕ) => g*(1-x^n)*(1-y^n)
    let A := F (1/4) (3/5) (1/3); let B := F (1/3) (1/2) (3/10)
    A 1=B 1 ∧ A 2=B 2 ∧ A 3≠B 3 := by
  intro F A B; norm_num [F,A,B]
