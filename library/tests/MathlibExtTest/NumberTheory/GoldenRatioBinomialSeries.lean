/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoldenRatioBinomialSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

private noncomputable def fixtureTerm (n k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) * ((Ring.choose ((3 * k + 2 : ℕ) - (n : ℤ)) k : ℤ) : ℝ) / 2 ^ (3 * k)

-- The factor of `S` is one at n = 2; it is not the n = 1 factor.
example : HasSum (fixtureTerm 2) (4 - Real.goldenRatio ^ 2) := by
  obtain ⟨S, hs, hS⟩ := goldenRatio_pow_eq_binomial_series.1 2 (by decide)
  have h : S = 4 - Real.goldenRatio ^ 2 := by
    norm_num at hS
    rw [Real.goldenRatio_sq]
    linarith
  rw [← h]
  exact hs

-- This series actually contains a negative term, unlike the second summation.
example : fixtureTerm 6 1 = -(1 / 16 : ℝ) := by
  norm_num [fixtureTerm, Ring.choose_one_right']

example : HasSum (fixtureTerm 6) ((64 - Real.goldenRatio ^ 6) / 48) := by
  obtain ⟨S, hs, hS⟩ := goldenRatio_pow_eq_binomial_series.1 6 (by decide)
  have h : S = (64 - Real.goldenRatio ^ 6) / 48 := by
    norm_num at hS
    linarith
  rw [← h]
  exact hs

example :
    HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) * ((3 * k + 1).choose k : ℝ) / 2 ^ (3 * k + 2))
      (2 - Real.goldenRatio) :=
  goldenRatio_pow_eq_binomial_series.2

end MetaMathlibExt
