/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneMarkedUrnCollisionCutoff
import Mathlib.Tactic

open Finset

-- At full exhaustion enumerate the two positions of the rare ticket;
-- for fresh draws enumerate the independent one-tick ticket pairs,
-- then take a product over ticks. Cross multiply the outcome counts.
example :
    let full := fun n : ℕ => ((range n ×ˢ range n).filter fun p => p.1=p.2).card
    let fresh := fun n : ℕ => ((range n ×ˢ range n).filter fun p => (p.1=0)=(p.2=0)).card
    full 7*(7^2)^7>7^2*(fresh 7)^7 ∧ full 8*(8^2)^8<8^2*(fresh 8)^8 := by decide
