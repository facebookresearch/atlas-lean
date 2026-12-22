/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.HypergeometricPositivity
import Mathlib.Tactic.NormNum

open ProbabilityTheory

-- Empty population and empty sample edge cases.
example : 0 < hypergeometricReal 0 0 0 0 :=
  (hypergeometricReal_zero_pos_iff (by decide) (by decide)).2 (by decide)

example : 0 < hypergeometricReal 5 0 5 0 :=
  (hypergeometricReal_zero_pos_iff (by decide) (by decide)).2 (by decide)

example : 0 < hypergeometricReal 5 5 0 0 :=
  (hypergeometricReal_zero_pos_iff (by decide) (by decide)).2 (by decide)

-- Exact boundary `n₁ + n₂ = N` (positive) versus `n₁ + n₂ = N + 1` (zero).
example : 0 < hypergeometricReal 5 2 3 0 :=
  (hypergeometricReal_zero_pos_iff (by decide) (by decide)).2 (by decide)

example : ¬ 0 < hypergeometricReal 5 2 4 0 := by
  rw [hypergeometricReal_zero_pos_iff (by decide) (by decide)]
  decide

example : hypergeometricReal 5 2 3 0 = 1 / 10 := by
  norm_num [hypergeometricReal, Nat.choose]
