/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# The first-term approximation from Ramanujan's 1103 series

The reciprocal of the scaled first term is $9801/(2206\sqrt{2})$.
Independent bounds on $\pi$ give a rigorous error estimate without evaluating the series.
-/

namespace MathlibExt.Analysis.Ramanujan

/-- The approximation $9801/(2206\sqrt{2})$, obtained by taking the reciprocal of the scaled
first term in Ramanujan's formula (44), satisfies $0 < 9801/(2206\sqrt{2})-\pi < 8\cdot10^{-8}$.
This estimate does not assume the infinite series identity. -/
public theorem ramanujan1103_one_term_error :
    0 < 9801 / (2 * Real.sqrt 2 * 1103) - Real.pi ∧
      9801 / (2 * Real.sqrt 2 * 1103) - Real.pi < 8 / 10 ^ 8 := by
  have hs : 1.41421356237309504880 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ht : Real.sqrt 2 < 1.41421356237309504881 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h : 9801 / (2 * Real.sqrt 2 * 1103) = (9801 / 4412 : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

end MathlibExt.Analysis.Ramanujan
