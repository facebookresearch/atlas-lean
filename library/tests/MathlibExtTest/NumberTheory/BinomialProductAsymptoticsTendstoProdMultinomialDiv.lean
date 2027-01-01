/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
import MathlibExt.NumberTheory.CentralBinomialProductAsymptotics

/-!
# Tests for multinomial-product asymptotics

These tests specialize the multinomial limit to two equal parts and check the single-factorial
normalization and limiting constant for `k = 1`.
-/

namespace MathlibExtTest.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv

open Filter Topology MetaMathlibExt

example : factorialProductConstant 2 / factorialProductConstant 1 ^ 2 ∈ Set.Ioo 0 1 := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two, pow_two] using
    (tendsto_prod_multinomial_div 2 (by decide) (fun _ => 1) (fun _ => by decide)).2

example : factorialProductConstant 2 < factorialProductConstant 1 ^ 2 := by
  have h : factorialProductConstant 2 / factorialProductConstant 1 ^ 2 < 1 := by
    simpa [Fin.sum_univ_two, Fin.prod_univ_two, pow_two] using
      (tendsto_prod_multinomial_div 2 (by decide) (fun _ => 1) (fun _ => by decide)).2.2
  exact (div_lt_one (pow_pos (factorialProductConstant_pos 1) 2)).mp h

example :
    Tendsto (fun m : ℕ => (∏ n ∈ Finset.Icc 1 m, (n.centralBinom : ℝ)) /
        (factorialProductComparison 2 m / factorialProductComparison 1 m ^ 2))
      atTop (𝓝 (factorialProductConstant 2 / factorialProductConstant 1 ^ 2 *
        (2 * Real.pi) ^ (-(1 : ℝ) / 4))) := by
  have hn (n : ℕ) : Nat.multinomial Finset.univ (fun _ : Fin 2 => n) = n.centralBinom := by
    simpa only [Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two,
      Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.add_sub_cancel_left] using
      (Nat.choose_eq_factorial_div_factorial (Nat.le_add_right n n)).symm
  convert (tendsto_prod_multinomial_div 2 (by decide)
    (fun _ => 1) (fun _ => by decide)).1 using 1 <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, hn, pow_two]

-- At `k = 1`, `n = 2`, the factors in the numerator are `1!` and `2!`.
example : (∏ ν ∈ Finset.Icc 1 2, ((1 * ν).factorial : ℝ)) = 2 := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num [Nat.factorial]

-- Independently compress the same denominator: the power of `2` is `3 + 1 + 5/12`,
-- the power of `2π` is `1/4 + 1`, and the exponent of `e` is `-9/2 - 1/2`.
example :
    glaisherKinkelinConstant ^ (1 : ℕ) * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
        ((1 : ℝ) * Real.exp (-3 / 2) * 2) ^ ((1 : ℝ) * (2 * (2 + 1) / 2)) *
        (2 * Real.pi * 1 * Real.exp ((1 : ℝ) / 2 - 1) * 2) ^ ((2 : ℝ) / 2) *
        (2 : ℝ) ^ (((1 : ℝ) ^ 2 + 3 * 1 + 1) / (12 * 1)) =
      glaisherKinkelinConstant * (2 * Real.pi) ^ ((5 : ℝ) / 4) *
        (2 : ℝ) ^ ((53 : ℝ) / 12) * Real.exp (-5) := by
  have hA := glaisherKinkelinConstant_pos
  apply Real.log_injOn_pos (by change 0 < _; positivity) (by change 0 < _; positivity)
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, Real.log_exp,
    mul_one, one_mul]
  ring

-- The first limiting constant can be evaluated from the public logarithm formula.
example : factorialProductConstant 1 = Real.exp
    (Real.log (2 * Real.pi) / 4 + 1 / 12 - 2 * Real.log glaisherKinkelinConstant) := by
  rw [← Real.exp_log (factorialProductConstant_pos 1), log_factorialProductConstant_one]
  congr 1
  ring

example : Tendsto (fun n : ℕ => (∏ ν ∈ Finset.Icc 1 n, (ν.factorial : ℝ)) /
    (glaisherKinkelinConstant * (2 * Real.pi) ^ ((1 : ℝ) / 4) *
      (Real.exp (-3 / 2) * n) ^ ((n : ℝ) * (n + 1) / 2) *
      (2 * Real.pi * Real.exp (-1 / 2) * n) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 12)))
    atTop (𝓝 (factorialProductConstant 1)) := by
  convert tendsto_prod_factorial_mul_div 1 (by decide) using 1
  norm_num

-- The logarithmic Stirling remainder is eventually below one.
example : ∀ᶠ n : ℕ in atTop, stirlingRemainder n < 1 :=
  tendsto_stirlingRemainder_zero.eventually (gt_mem_nhds one_pos)

-- At `k = 1`, the summed remainders minus `log n / 12` converge to `log F₁`.
example : Tendsto (fun n : ℕ => (∑ ν ∈ Finset.Icc 1 n, stirlingRemainder ν) - Real.log n / 12)
    atTop (𝓝 (Real.log (factorialProductConstant 1))) := by
  simpa using tendsto_sum_stirlingRemainder_mul_sub_log_div 1 one_pos

end MathlibExtTest.NumberTheory.BinomialProductAsymptoticsTendstoProdMultinomialDiv
