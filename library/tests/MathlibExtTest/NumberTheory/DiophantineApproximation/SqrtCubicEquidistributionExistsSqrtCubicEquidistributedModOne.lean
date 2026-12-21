/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.SqrtCubicEquidistributionExistsSqrtCubicEquidistributedModOne
import Mathlib.Tactic.NormNum

/-! # Tests for square roots of cubics modulo one -/

open Filter Finset

-- The polynomial changes sign between 1 and 2, so its positive tail must start after 1.
example :
    let q := fun x : ℝ => 2 * x ^ 3 + (-3) * x ^ 2 + 4 * x + (-5)
    let f := fun n : ℕ => Real.sqrt (q n)
    ∃ T : ℕ, 2 ≤ T ∧ (∀ t : ℝ, T ≤ t → 0 < q t) ∧
      Tendsto (fun N : ℕ =>
        ((range N).filter (fun n => 1 / 4 ≤ Int.fract (f (T + n)) ∧
          Int.fract (f (T + n)) < 3 / 4)).card / (N : ℝ)) atTop (nhds (1 / 2)) ∧
      ∃ C : ℝ, ∀ N : ℕ, T ≤ N →
        ‖∑ n ∈ Icc T N, Complex.exp (2 * Real.pi * Complex.I *
          (((-2 : ℝ) * f n : ℝ) : ℂ))‖ ≤
          C * ((2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) +
            (2 : ℝ) ^ (-(1 / 2) : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) + 1) := by
  intro q f
  obtain ⟨T, ht, hp, hd, C, hc⟩ :=
    MetaMathlibExt.exists_sqrt_cubic_equidistributed_mod_one
      (b := -3) (c := 4) (d := -5) (by norm_num : (0 : ℝ) < 2)
  refine ⟨T, ?_, hp, ?_, C, ?_⟩
  · by_contra! h
    have h1 : T = 1 := by omega
    have H := hp 1 (by simp [h1])
    norm_num at H
  · rw [show (1 / 2 : ℝ) = 3 / 4 - 1 / 4 by norm_num]
    exact hd _ _ (by norm_num) (by norm_num) (by norm_num)
  · intro N hn
    simpa only [Int.cast_neg, Int.cast_ofNat, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      using hc N hn (-2) (by norm_num)
