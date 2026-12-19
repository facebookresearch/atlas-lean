/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzConjugateGoldenFiniteImprovements

open MetaMathlibExt Real

example : {r : ℚ | |goldenConj - r| < (1 / 3 : ℝ) / (r.den : ℝ) ^ 2}.Finite := by
  apply hurwitz_conjugate_golden_finite_improvements _ (by norm_num)
  have h : √(5 : ℝ) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  apply (lt_div_iff₀ (by positivity)).mpr; linarith

/-- A nonempty case: at `C = 2/5` the rational `-1` lies in the set. -/
example : (-1 : ℚ) ∈ {r : ℚ | |goldenConj - r| < (2 / 5 : ℝ) / (r.den : ℝ) ^ 2} := by
  have h : (11 / 5 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √(5 : ℝ) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [Set.mem_ofPred_eq, Rat.den_neg_eq_den, Rat.den_ofNat, Nat.cast_one, one_pow, div_one,
    Rat.cast_neg, Rat.cast_one, sub_neg_eq_add, goldenConj]
  rw [abs_of_pos (by linarith)]; linarith

example : {r : ℚ | |goldenConj - r| < (2 / 5 : ℝ) / (r.den : ℝ) ^ 2}.Finite := by
  apply hurwitz_conjugate_golden_finite_improvements _ (by norm_num)
  have h : √(5 : ℝ) < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  apply (lt_div_iff₀ (by positivity)).mpr; linarith
