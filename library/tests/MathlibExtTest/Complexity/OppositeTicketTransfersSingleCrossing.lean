/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OppositeTicketTransfersSingleCrossing
import Mathlib.Tactic

open Finset

-- Count subset masks within each physical block, not differences of
-- already tabulated binomial coefficients. A crossing need not happen
-- immediately after the pair sample.
example :
    let subs := fun m k : ℕ => ((List.range ((2^m+31)/32)).map fun b =>
      ((List.range 32).filter fun t => let u := 32*b+t
        decide (u<2^m) && decide (((List.range m).filter u.testBit).length=k)).length).sum
    let a := fun k => subs 1 k+subs 7 k+subs 7 k+subs 8 k
    let b := fun k => subs 2 k+subs 6 k+subs 6 k+subs 9 k
    b 2<a 2 ∧ b 3<a 3 ∧ a 4<b 4 ∧ a 9<b 9 := by decide
