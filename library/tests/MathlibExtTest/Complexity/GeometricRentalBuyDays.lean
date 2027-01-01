/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricRentalBuyDays
import Mathlib.Tactic

-- For each fixed B the compared lotteries have equal mean buy day. Over these eight
-- equally weighted continuation paths, spreading raises expected spend.
private def spend (B day bits : ℕ) := Id.run do
  let mut bill := 0
  for i in List.range day do
    bill := bill+1
    if bits/2^i%2=0 then return bill
  return bill+B
private def total (B day : ℕ) := ((List.range 8).map (spend B day)).sum

example : total 4 1=24 ∧ total 4 0+total 4 2=52 ∧ total 6 1+total 6 2=56 ∧
    total 6 0+total 6 3=68 := by decide
