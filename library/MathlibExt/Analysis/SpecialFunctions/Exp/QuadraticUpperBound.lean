/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A quadratic upper bound for the exponential on the unit interval

For `0 ≤ x ≤ 1`, `exp x ≤ 1 + x + (e - 2) x ^ 2`, with `e = exp 1`; both sides agree at `x = 0`
and at `x = 1`. The proof compares the exponential series term by term: `x ^ n ≤ x ^ 2` for
`n ≥ 2`, and the coefficients of the terms of degree at least two sum to `e - 2`. The series is
Mathlib's `NormedSpace.expSeries_div_hasSum_exp`.

Mathlib's `Real.abs_exp_sub_one_sub_id_le` gives the constant `1` in place of `e - 2` on
`|x| ≤ 1`, and `Real.exp_bound` with two terms gives `3 / 4`; the constant `e - 2` is the least
possible here, since equality holds at `x = 1`.
-/

@[expose] public section

namespace Real

/-- **A quadratic upper bound for the exponential on $[0, 1]$.** Let $e = e^1$. For every real
number $x$ with $0 \le x \le 1$,
$$e^x \le 1 + x + (e - 2)\,x^2.$$

Source: [S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems* (Section 4.2, the proof of Theorem 4.4, p. 52)][bubeck2012regret]
(not read; unverified). -/
theorem exp_le_one_add_add_exp_one_sub_two_mul_sq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + (Real.exp 1 - 2) * y ^ 2 := by
  have hs : ∀ z : ℝ, HasSum (fun n : ℕ ↦ z ^ n / n.factorial) (Real.exp z) := fun z ↦ by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h1 : HasSum (fun n : ℕ ↦ y ^ 2 * (1 / n.factorial) +
      ((if n = 0 then 1 - y ^ 2 else 0) + (if n = 1 then y - y ^ 2 else 0)))
      (y ^ 2 * Real.exp 1 + ((1 - y ^ 2) + (y - y ^ 2))) := by
    refine ((hs 1).mul_left (y ^ 2) |>.congr_fun ?_).add
      ((hasSum_ite_eq 0 (1 - y ^ 2)).add (hasSum_ite_eq 1 (y - y ^ 2)))
    intro n
    simp
  have hle : ∀ n : ℕ, y ^ n / n.factorial ≤ y ^ 2 * (1 / n.factorial) +
      ((if n = 0 then 1 - y ^ 2 else 0) + (if n = 1 then y - y ^ 2 else 0)) := by
    intro n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hf : (0 : ℝ) < (n + 1 + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
      have hp : y ^ (n + 1 + 1) ≤ y ^ 2 := pow_le_pow_of_le_one hy0 hy1 (by omega)
      rw [ite_eq_right (show n + 1 + 1 ≠ 0 by omega), ite_eq_right (show n + 1 + 1 ≠ 1 by omega),
        add_zero, add_zero, mul_one_div]
      exact div_le_div_of_nonneg_right hp hf.le
  have := hasSum_le hle (hs y) h1
  linarith

end Real
