/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.Propagation

/-!
# Propagation beyond the last checked input
-/

open MathlibExt.PartitionCongruences UpperHalfPlane

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

example : cutoff 5 = 6 ∧ cutoff 7 = 8 ∧ cutoff 11 = 57 := by decide

example (F : ℕ → ℍ → ℂ) (A : ℕ → PowerSeries ℂ)
    (h : Family (integral 11) 11 F A) (hb : Base 11 F) : Good 11 F 1 57 :=
  hb.propagate h (by decide) (by decide)
