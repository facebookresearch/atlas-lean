/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciTransitionsOfTheGoldenRatioApproximationLattice

open MetaMathlibExt

example :
    let g := Real.goldenRatio
    let t : ℕ → ℝ
      | 0 => 1 / (1 - (2 - g) ^ 2)
      | n + 1 => ((Nat.fib (n + 3) : ℝ) ^ 2 - (Nat.fib (n + 2) : ℝ) ^ 2) *
          g ^ (2 * (n + 2) + 1)
    StrictMono t :=
  fibonacci_transitions_of_the_golden_ratio_lattice.1
