/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripLimit

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Filter Real Asymptotics MetaMathlibExt
open ArithmeticFunction (cardDistinctFactors)

example :
    (fun n : ℕ => (cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ)) ~[atTop]
      fun n : ℕ => 2 * Real.sqrt n / log n :=
  large_part_asymptotic

example : ∃ κ : ℝ, 1 < κ ∧
    (fun n : ℕ => (cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ)) ~[atTop]
      fun n : ℕ => κ * Real.sqrt n / log n :=
  ⟨2, by norm_num, large_part_asymptotic⟩
