/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedSplitQuartetRange
import Mathlib.Tactic

open Finset

-- Fix the first sampled name. Each later name must have the same agreement
-- bit as that first name, otherwise the relation of those two names differs.
private def tuples (n a b : ℕ) := ∑ i∈range 8,
  (∑ j∈range 8,if (a.testBit i == b.testBit i) = (a.testBit j == b.testBit j) then 1 else 0)^n

example :
    let all := [15,23,39,71,135,27,43,75,139,51,83,147,99,163,195,29,45,77,
      141,53,85,149,101,165,197,57,89,153,105,169,201,113,177,209,225]
    let seven := [85,51,153,15,165,195,105]
    let count := fun (s : List ℕ) n => (s.map (tuples n 15)).sum
    count all 1=5*count seven 1 ∧ count all 3<5*count seven 3 := by decide
