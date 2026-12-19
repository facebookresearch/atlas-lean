/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealDyadicWeakApproximationMinusOneEight

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example : |(-40 / 43 : ℚ) + 1| < 1 / 10 ∧ padicNorm 2 (8 - (-40 / 43)) < 1 / 10 := by
  have h := (real_dyadic_weak_approximation_minus_one_eight 7 (by decide)).2.2 (by decide)
  norm_num at h ⊢; exact h
