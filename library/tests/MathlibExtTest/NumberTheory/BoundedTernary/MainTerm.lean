/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.MainTerm
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary ArithmeticFunction

-- For a sequence supported through two and a cutoff of six, all inner cutoffs are at least three.
example (g : ArithmeticFunction ℝ) :
    let f := cut g 2
    |(1 - 1/2) * series (f * ↑zeta : ArithmeticFunction ℝ) (1/2) 6 -
      (6 : ℝ) ^ (1 - 1/2 : ℝ) * series f 1 6 - discrepancy (1/2) 6 * series f (1/2) 6| ≤
      mass f (1/2) 6 * (3 : ℝ) ^ (-(1/2) : ℝ) := by
  intro f
  simpa using main_term f (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (fun _ h => cut_zero g h) (Y := 2) (X := 6) (Z := 3) (by decide) (by decide)
