/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicBlockDenominatorDrop
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum.GCD

namespace MathlibExt.NumberTheory.HarmonicBlockDenominatorDropErdosProblem290Wanted

/-- The statement is proved and available under its name. -/
example : harmonicBlockDenominatorDrops :=
  harmonicBlockDenominatorDrops_holds

/-- For `a = 1` the proof takes `b = 5`. The denominator is `60` up to `b`. -/
example : (harmonicBlock 1 5).den = 60 := by
  have h : harmonicBlock 1 5 = ((137 : ℤ) : ℚ) / (60 : ℤ) := by
    norm_num [harmonicBlock, Finset.sum_Icc_succ_top]
  rw [h]
  exact_mod_cast Rat.den_div_eq_of_coprime (a := 137) (b := 60) (by norm_num) (by norm_num)

/-- It drops to `20` when the term `1/6` is added. -/
example : (harmonicBlock 1 6).den = 20 := by
  have h : harmonicBlock 1 6 = ((49 : ℤ) : ℚ) / (20 : ℤ) := by
    norm_num [harmonicBlock, Finset.sum_Icc_succ_top]
  rw [h]
  exact_mod_cast Rat.den_div_eq_of_coprime (a := 49) (b := 20) (by norm_num) (by norm_num)

end MathlibExt.NumberTheory.HarmonicBlockDenominatorDropErdosProblem290Wanted
