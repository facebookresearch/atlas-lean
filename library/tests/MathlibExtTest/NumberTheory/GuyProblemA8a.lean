/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GuyProblemA8a

open MathlibExt.NumberTheory.GuyProblemA8aWanted

example : ∀ c : ℝ, 0 < c →
    Set.Infinite { n : ℕ | 0 < n ∧
      (primeGap (n - 1) : ℝ) >
        c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
          (Real.log (Real.log (Real.log (n : ℝ))) ^ 2) } :=
  conjecture_holds

example : Set.Infinite { n : ℕ | 0 < n ∧
    (primeGap (n - 1) : ℝ) >
      1 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
        Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
        (Real.log (Real.log (Real.log (n : ℝ))) ^ 2) } :=
  conjecture_holds 1 zero_lt_one
