/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PositiveLogDerivative
import Mathlib.Tactic.NormNum

open RiemannXi

example : gammaTerm 0 3 = 1 / 2 - 1 / 5 := by norm_num [gammaTerm]

example (h : RiemannHypothesis) :
    DifferentiableAt ℂ (logDeriv riemannXi) 1 :=
  differentiableAt_logDeriv_riemannXi h (by norm_num)

example (h : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 3 →
      ‖logDeriv riemannXi s‖ ≤ C * Real.sqrt (3 + |s.im|) :=
  logDeriv_riemannXi_bound h (by norm_num)
