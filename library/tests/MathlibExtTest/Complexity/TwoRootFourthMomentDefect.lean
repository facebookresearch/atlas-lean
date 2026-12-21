/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRootFourthMomentDefect
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (mean : ∑ i, p i*x i = 0) (var : ∑ i, p i*x i^2 = 1)
    (skew : ∑ i, p i*x i^3 = 0) (four : ∑ i, p i*x i^4 = 1) (i : I) (hi : 0 < p i) :
    x i = -1 ∨ x i = 1 := by
  have H := (two_root_fourth_moment_defect p x hp mass mean var).2.2
  rw [skew,four] at H; have e := H.mp (by norm_num) i hi
  have root : sqrt (4:ℝ) = 2 := by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]
  norm_num [root] at e; exact e
