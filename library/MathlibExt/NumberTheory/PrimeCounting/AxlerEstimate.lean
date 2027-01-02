/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Axler's auxiliary function for the logarithmic comparison

An affine lower bound for the exponential and a constant upper bound for the logarithm
suffice on the whole half-line starting at $3.046$.
-/

namespace AxlerEstimate

open Real

/-- Axler's auxiliary function for real $x \ge 2.5$ is
$$e^x-0.87\left(e^x+x+\log\left(1+(x-1)e^{-x}+(x-2)e^{-2x}\right)\right).$$
The same formula defines it on all real inputs using `Real.log` for the natural logarithm.

Source: [C. Axler, *New Estimates for the $n$th Prime Number* (p. 11, proof of Lemma 15,
lines 534–539 of the journal's LaTeX source)][axler2019new] (not read; unverified). -/
@[expose] public noncomputable def aux (x : ℝ) : ℝ :=
  exp x - 0.87 * (exp x + x + log (1 + (x - 1) * exp (-x) + (x - 2) * exp (-2 * x)))

-- Taking the tenth power keeps the Taylor sum short.
private lemma exp_lower : (21.03 : ℝ) ≤ exp 3.046 := by
  have h : (1.35608 : ℝ) ≤ exp 0.3046 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.3046) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc
    (21.03 : ℝ) ≤ 1.35608 ^ 10 := by norm_num
    _ ≤ exp 0.3046 ^ 10 := pow_le_pow_left₀ (by norm_num) h _
    _ = exp 3.046 := by rw [← exp_nat_mul]; norm_num

/-- For every real $x \ge 3.046$, Axler's auxiliary function
$e^x-0.87(e^x+x+\log(1+(x-1)e^{-x}+(x-2)e^{-2x}))$ is nonnegative.

Source: [C. Axler, *New Estimates for the $n$th Prime Number* (p. 11, proof of Lemma 15,
lines 534–539 of the journal's LaTeX source)][axler2019new] (not read; unverified). -/
public theorem nonnegative (x : ℝ) (hx : 3.046 ≤ x) : 0 ≤ aux x := by
  have lower : (x - 3.046 + 1) * 21.03 ≤ exp x := by
    calc
      _ ≤ exp (x - 3.046) * exp 3.046 :=
        mul_le_mul (add_one_le_exp _) exp_lower (by norm_num) (exp_pos _).le
      _ = exp x := by rw [← exp_add, sub_add_cancel]
  have h₁ : (x - 1) * exp (-x) ≤ 2.046 / 21.03 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos x) (by norm_num)]
    linarith only [hx, lower]
  have h₂ : (x - 2) * exp (-2 * x) ≤ 1.046 / 21.03 ^ 2 := by
    have h := exp_lower.trans (exp_le_exp.mpr hx)
    rw [neg_mul, exp_neg, two_mul, exp_add, ← div_eq_mul_inv,
      div_le_div_iff₀ (mul_pos (exp_pos x) (exp_pos x)) (by norm_num)]
    linarith only [hx, lower, mul_le_mul_of_nonneg_right h (exp_pos x).le]
  have hlog : log (1 + (x - 1) * exp (-x) + (x - 2) * exp (-2 * x)) ≤ 0.096 := by
    have ha : 0 < x - 1 := by linarith only [hx]
    have hb : 0 < x - 2 := by linarith only [hx]
    apply (log_le_iff_le_exp (by positivity)).mpr
    linarith only [h₁, h₂, quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.096)]
  unfold aux
  linarith only [hx, lower, hlog]

end AxlerEstimate
