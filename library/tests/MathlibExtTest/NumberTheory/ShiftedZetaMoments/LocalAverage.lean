/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalAverage

/-! # A single harmonic at one prime -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Complex
open scoped BigOperators

example (a : ℝ) :
    (𝔼 j : Fin 4, Real.exp (2 * ((a : ℂ) * I ^ j.val).re)) ≤
      Real.exp (a ^ 2 + (a ^ 2) ^ 2 / 2) := by
  simpa using average_exp_sharp a 0

example (b z : ℝ) :
    (𝔼 j : Fin 4, Real.exp (2 * z * ((b : ℂ) * (I ^ j.val) ^ 2).re)) ≤
      Real.exp (2 * z ^ 2 * b ^ 2) := by
  simpa using average_exp_scaled 0 b z

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
