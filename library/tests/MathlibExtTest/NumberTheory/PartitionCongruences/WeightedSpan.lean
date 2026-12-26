/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.WeightedSpan

/-!
# Multiplication by a scaled eta parameter at seven
-/

open MathlibExt.PartitionCongruences

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

example : (7 : ℂ) • (Eta.quotient 7 ^ 4) ∈
    multipliers 7 (fun n ↦ (Eta.quotient 7 ^ 4) ^ n) := by
  have h := family_seven (integral 7)
  apply Weighted.multiplier h
  have hs := Weighted.atom (p := 7) (F := fun n ↦ (Eta.quotient 7 ^ 4) ^ n) 1 (by decide)
  norm_num [MathlibExt.PartitionCongruences.slope] at hs
  exact hs
