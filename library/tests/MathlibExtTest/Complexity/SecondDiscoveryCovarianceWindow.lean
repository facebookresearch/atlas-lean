/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SecondDiscoveryCovarianceWindow
import Mathlib.Tactic

-- Name zero has seven tickets and each of seven other names one. Count the
-- first, second and last names directly. Each intervening ticket must avoid
-- the final name for that name to be new, regardless of which tickets came first.
private def weight (i : ℕ) := if i=0 then 7 else 1
private def tally (n : ℕ) (tag : ℕ) := ((List.range 8).map fun a => ((List.range 8).map fun b =>
  ((List.range 8).map fun c => let newLast := c≠a ∧ c≠b
    let mult := weight a*weight b*weight c
    if tag=1 then (if a≠b then mult*14^n else 0)
    else if tag=2 then (if newLast then mult*(14-weight c)^n else 0)
    else if a≠b ∧ newLast then mult*(14-weight c)^n else 0).sum).sum).sum
private def positive (n : ℕ) := decide (tally n 1*tally n 2<tally n 3*14^(n+3))

example : positive 0=true ∧ positive 1=false := by decide
