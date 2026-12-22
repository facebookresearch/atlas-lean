/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinExceptionalCountRpow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean

open Filter MetaMathlibExt

-- The estimate specialises to a square-root bound for real cutoffs.
example : (fun x : ℝ => ((robinExceptionalSet x).card : ℝ)) =O[atTop] Real.sqrt := by
  simpa only [← Real.sqrt_eq_rpow] using
    card_robinExceptionalSet_isBigO_rpow (1 / 2) (by norm_num)

-- Restricting the cutoff to integers still allows an arbitrary positive real exponent.
example (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => ((robinExceptionalSet n).card : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε :=
  (card_robinExceptionalSet_isBigO_rpow ε hε).comp_tendsto tendsto_natCast_atTop_atTop
