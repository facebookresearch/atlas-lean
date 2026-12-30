/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicDivisorClassesErdosProblem448
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.DyadicDivisorClassesErdosProblem448Wanted

example : dyadicDivisorClassCount 12 = 4 ∧ (12 : ℕ).divisors.card = 6 := by decide

example : dyadicDivisorClassCount 30 = 5 ∧ (30 : ℕ).divisors.card = 8 := by decide

example : ∃ ε : ℝ, 0 < ε ∧
    ¬ {n : ℕ | (dyadicDivisorClassCount n : ℝ) < ε * n.divisors.card}.HasDensity 1 := by
  by_contra! h
  exact dyadicDivisorClassCountSmallAlmostAlways_refuted h

example : (dyadicDivisorClassCount 30 : ℝ) < (2 / 3 : ℝ) * (30 : ℕ).divisors.card ∧
    ¬ (dyadicDivisorClassCount 12 : ℝ) < (2 / 3 : ℝ) * (12 : ℕ).divisors.card := by
  rw [show dyadicDivisorClassCount 30 = 5 by decide, show (30 : ℕ).divisors.card = 8 by decide,
    show dyadicDivisorClassCount 12 = 4 by decide, show (12 : ℕ).divisors.card = 6 by decide]
  norm_num
