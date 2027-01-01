/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.ChiSquareLaurentMassart

/-! Tests for `MathlibExt.Probability.Concentration.ChiSquareLaurentMassart`. -/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.Concentration.ChiSquareLaurentMassart

-- At `x = 0` the upper bound is the trivial bound `1`.
example : (chiSquareMeasure 1).real {z | 2 * √((1 : ℕ) * (0 : ℝ)) + 2 * 0 ≤ z - (1 : ℕ)} ≤ 1 := by
  simpa using measureReal_chiSquare_upper_tail_le (d := 1) one_pos le_rfl

-- With `d = 4` and `x = 1`: `P(X - 4 ≥ 6) ≤ e⁻¹`.
example : (chiSquareMeasure 4).real {z | 6 ≤ z - 4} ≤ exp (-1) := by
  have h := measureReal_chiSquare_upper_tail_le (d := 4) (by norm_num) (x := 1) zero_le_one
  have hs : √(((4 : ℕ) : ℝ) * 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) * 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hs] at h
  convert h using 3
  norm_num

-- With `d = 9` and `x = 1`: `P(9 - X ≥ 6) ≤ e⁻¹`.
example : (chiSquareMeasure 9).real {z | 6 ≤ 9 - z} ≤ exp (-1) := by
  have h := measureReal_chiSquare_lower_tail_le (d := 9) (by norm_num) (x := 1) zero_le_one
  have hs : √(((9 : ℕ) : ℝ) * 1) = 3 := by
    rw [show ((9 : ℕ) : ℝ) * 1 = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hs] at h
  convert h using 3
  norm_num

-- The two tails give the two-sided bound `P(|X - d| ≥ 2 √(d x) + 2 x) ≤ 2 e^{-x}`.
example {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (chiSquareMeasure d).real {z | 2 * √(d * x) + 2 * x ≤ |z - d|} ≤ 2 * exp (-x) := by
  have : IsProbabilityMeasure (chiSquareMeasure d) := isProbabilityMeasure_chiSquareMeasure hd
  have hsub : {z : ℝ | 2 * √(d * x) + 2 * x ≤ |z - d|} ⊆
      {z | 2 * √(d * x) + 2 * x ≤ z - d} ∪ {z | 2 * √(d * x) ≤ d - z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rcases le_total 0 (z - d) with h | h
    · left
      rwa [abs_of_nonneg h] at hz
    · right
      rw [abs_of_nonpos h] at hz
      linarith
  calc (chiSquareMeasure d).real {z | 2 * √(d * x) + 2 * x ≤ |z - d|}
      ≤ (chiSquareMeasure d).real
          ({z | 2 * √(d * x) + 2 * x ≤ z - d} ∪ {z | 2 * √(d * x) ≤ d - z}) :=
        measureReal_mono hsub
    _ ≤ (chiSquareMeasure d).real {z | 2 * √(d * x) + 2 * x ≤ z - d} +
          (chiSquareMeasure d).real {z | 2 * √(d * x) ≤ d - z} := measureReal_union_le _ _
    _ ≤ exp (-x) + exp (-x) := add_le_add (measureReal_chiSquare_upper_tail_le hd hx)
          (measureReal_chiSquare_lower_tail_le hd hx)
    _ = 2 * exp (-x) := by ring

end MathlibExtTest.Probability.Concentration.ChiSquareLaurentMassart
