/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.XiGrowth
import Mathlib.Tactic.NormNum

open RiemannXi

example (h : RiemannHypothesis) : 0 ≤ (logDeriv riemannXi 1).re :=
  logDeriv_riemannXi_re_nonneg h (by norm_num)

example (h : RiemannHypothesis) : riemannXi (3 / 4 : ℂ) ≠ 0 :=
  riemannXi_ne_zero_of_half_lt_re h (by norm_num [Complex.div_re, Complex.normSq_apply])

example : ‖2 * riemannXi (1 + 80)‖ ≤ Real.exp (10 * 20 * Real.log 20) :=
  norm_two_mul_riemannXi_le (by norm_num) (by norm_num)
