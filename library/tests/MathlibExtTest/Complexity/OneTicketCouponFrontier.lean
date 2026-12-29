/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneTicketCouponFrontier
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count ticket outcomes in each desk, including the all-miss word.
-- At two tickets per diversified desk, compare four or five tickets at the
-- large desk with a single ticket at the other, at two actual miss rates.
example :
    let success := fun (n hit miss : ℕ) => ∑ w∈range (2^n),if w=0 then 0 else
      ∏ i∈range n,(if w.testBit i then hit else miss)
    let left := fun n h m => success 1 h m*success n h m
    let right := fun n h m => (success 2 h m)^2*(h+m)^(n-3)
    left 4 1 4<right 4 1 4 ∧ left 5 1 1<right 5 1 1 ∧ right 5 1 4<left 5 1 4 := by decide
