/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.EvenZeros
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Complex

example : (logDeriv (fun z : ℂ => z + 1) (-2)).re ≤ (logDeriv (fun z : ℂ => z + 1) 0).re := by
  apply MetaMathlibExt.logDeriv_re_le_of_zeros_between
    (fun z => ((hasDerivAt_id' z).differentiableAt).add_const 1) (by simp) (C := 4) (by norm_num)
    _ (by norm_num) (by norm_num)
  · intro a ha
    have h : a = -1 := eq_neg_of_add_eq_zero_left ha
    norm_num [h]
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
    intro u hu
    have h := Real.log_le_log (Real.exp_pos _) hr
    rw [Real.log_exp] at h
    apply (norm_add_le _ _).trans
    rw [hu, norm_one]
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [Real.exp_pos 1]
