/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NewDenominatorFractionsAverage

/-! # Boundary and representability checks for new fractions -/

open MathlibExt.NumberTheory.NewDenominatorFractionsAverageErdosProblem1000Wanted

-- There are no earlier denominators at index zero, and the empty average is zero.
example (n : ℕ → ℕ) : newFractionCount n 0 = n 0 := by simp [newFractionCount]
example (n : ℕ → ℕ) : newFractionAverage n 0 = 0 := by simp [newFractionAverage]

-- With denominators 6 then 10, both 5/10 and 10/10 can already be written over 6.
-- A test for equality of reduced denominators would incorrectly count both of them.
example : newFractionCount (fun k => 6 + 4 * k) 1 = 8 := by decide

example : ∃ n : ℕ → ℕ, StrictMono n ∧ 0 < n 0 ∧
    Filter.Tendsto (newFractionAverage n) Filter.atTop (nhds 0) :=
  newFractionAverageTendsToZero_holds
