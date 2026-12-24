/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuotedTradeabilityFloor
import Mathlib.Tactic

-- Each book has sixteen seller/buyer ticket pairs. Count at the actual quoted
-- price and separately ask whether there exists a price in each pair's interval.
private def book (sell buy : List ℕ) := sell.flatMap fun a => buy.map fun b => (a,b)
private def posted (s : List (ℕ × ℕ)) (i : ℕ) := (s.filter fun z => z.1 ≤ i ∧ i ≤ z.2).length
private def tradable (s : List (ℕ × ℕ)) := (s.filter fun z => z.1 ≤ z.2).length

example : let a := book [0,1,1,1] [0,0,0,2]; let b := book [0,1,2,2] [0,0,1,2]
    ([0,1,2]:List ℕ).all (fun i => decide (posted a i=4 ∧ posted b i=4)) ∧
      tradable a=7 ∧ tradable b=8 := by decide
