/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorCountRatioDenseErdosProblem964
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.DivisorCountRatioDenseErdosProblem964Wanted

-- Test the exact endpoints, order of the ratio and domain without using the named proposition.
example (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ n : ℕ, 1 ≤ n ∧ a < ((n + 1).divisors.card : ℝ) / n.divisors.card ∧
      ((n + 1).divisors.card : ℝ) / n.divisors.card < b :=
  divisorCountRatioDense_holds a b ha hab

-- Even an interval strictly below one has a witness other than the first term.
example : ∃ n : ℕ, 1 < n ∧ ((n + 1).divisors.card : ℝ) / n.divisors.card < 1 := by
  obtain ⟨n, hn, _, h⟩ := divisorCountRatioDense_holds (1/2) 1 (by norm_num) (by norm_num)
  refine ⟨n, ?_, h⟩
  by_contra! hle
  obtain rfl : n = 1 := by omega
  rw [show (1+1 : ℕ).divisors.card = 2 by decide, show (1 : ℕ).divisors.card = 1 by decide] at h
  norm_num at h

-- Approximation from strictly above a prescribed value, without assuming exact attainment.
example (x ε : ℝ) (hx : 0 < x) (he : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < ((n + 1).divisors.card : ℝ) / n.divisors.card - x ∧
      ((n + 1).divisors.card : ℝ) / n.divisors.card - x < ε := by
  obtain ⟨n, hn, hl, hu⟩ := divisorCountRatioDense_holds x (x + ε) hx (by linarith)
  exact ⟨n, hn, sub_pos.mpr hl, by linarith⟩
