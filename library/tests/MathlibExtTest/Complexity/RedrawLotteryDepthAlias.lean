/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RedrawLotteryDepthAlias
import Mathlib.Tactic

-- Each successive draw uses sixty equally likely tickets, divisible by every
-- remaining named weight. Whole-group redraw instead uses weights seven and
-- three. Count all distinct orders with and without the special name.
private def stage (k : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (excludeFirst : Bool) :=
  ∑ i∈Finset.range 4,∑ j∈Finset.range 4,∑ l∈Finset.range (if k=2 then 1 else 4),
    if i=j ∨ (k≠2 ∧ (l=i ∨ l=j)) ∨ (excludeFirst ∧ (i=0 ∨ j=0 ∨ (k≠2 ∧ l=0))) then 0 else mass i j l
private def w (i : ℕ) := if i=0 then 2 else 1
private def sequential (k i j l : ℕ) :=
  12*w i*(60/(5-w i))*w j*(if k=2 then 1 else (60/(5-w i-w j))*w l)
private def redraw (k i j l : ℕ) :=
  (if i=0 then 7 else 3)*(if j=0 then 7 else 3)*(if k=2 then 1 else if l=0 then 7 else 3)

example :
    let s := fun k => stage k (sequential k); let r := fun k => stage k (redraw k)
    s 2 true*r 2 false=r 2 true*s 2 false ∧ s 3 true*r 3 false<r 3 true*s 3 false := by decide
