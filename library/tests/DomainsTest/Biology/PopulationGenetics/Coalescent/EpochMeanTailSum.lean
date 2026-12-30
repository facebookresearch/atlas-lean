/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.EpochMeanTailSum

/-! # Tests for the endpoints of epoch-mean tail sums -/

open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

-- The tests export no declarations.
set_option linter.privateModule false

example (η : ℝ → ℝ) :
    epochMeanTailSum η 3 2 = epochMean η 3 2 + epochMean η 3 3 := by
  rw [epochMeanTailSum, show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide]
  simp

example (η : ℝ → ℝ) (n : ℕ) : epochMeanTailSum η n n = epochMean η n n := by
  simp [epochMeanTailSum]

example (η : ℝ → ℝ) (n : ℕ) : epochMeanTailSum η n (n + 1) = 0 := by
  simp [epochMeanTailSum]
