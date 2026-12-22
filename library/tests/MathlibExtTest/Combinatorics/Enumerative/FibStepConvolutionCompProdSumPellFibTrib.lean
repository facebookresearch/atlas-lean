/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTrib
import MathlibExt.NumberTheory.PellNumberRecurrence

/-! # Tests for the Pell–Fibonacci–tribonacci triple convolution -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTrib

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted MetaMathlibExt PowerSeries

-- Solve the public denominator equations degree by degree. The shifts are evaluated
-- first so a term of degree less than its shift contributes zero, not another coefficient.
private lemma two_coeff (n : ℕ) :
    coeff n (fibStepGF 2) = (if n = 1 then 1 else 0) +
      coeff n (X ^ 1 * fibStepGF 2) + coeff n (X ^ 2 * fibStepGF 2) := by
  have h := congrArg (coeff n (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF 2)
  norm_num [Finset.sum_Icc_succ_top, sub_mul, add_mul, coeff_X] at h ⊢
  linear_combination h

private lemma three_coeff (n : ℕ) :
    coeff n (fibStepGF 3) = (if n = 1 then 1 else 0) +
      coeff n (X ^ 1 * fibStepGF 3) + coeff n (X ^ 2 * fibStepGF 3) +
        coeff n (X ^ 3 * fibStepGF 3) := by
  have h := congrArg (coeff n (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF 3)
  norm_num [Finset.sum_Icc_succ_top, sub_mul, add_mul, coeff_X] at h ⊢
  linear_combination h

local macro "compute_coefficients" : tactic =>
  `(tactic| (
    have hf := two_coeff 0
    have ht := three_coeff 0
    norm_num [coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply] at hf ht
    repeat
      first | rw [two_coeff] | rw [three_coeff]
      norm_num [coeff_X_pow_mul', hf, ht]))

-- Only the composition (1, 1, 1) contributes at degree three.
example : 2 * compProdSum (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 2, fibStep 3] i k) 3 =
    2 := by
  apply Int.cast_injective (α := ℚ)
  have h := compProdSum_cons (fun t => (pellNumber t : ℤ))
    (fun (i : Fin 2) k => fibStep (![2, 3] i) k) 3
  have hseq : (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 2, fibStep 3] i k) =
      Fin.cons (α := fun _ => ℕ → ℤ) (fun t => (pellNumber t : ℤ))
        (fun (i : Fin 2) k => fibStep (![2, 3] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hseq, h]
  push_cast
  simp only [cast_compProdSum_fibStep, Fin.prod_univ_two, show ![2, 3] (0 : Fin 2) = 2 from rfl,
    show ![2, 3] (1 : Fin 2) = 3 from rfl]
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    pellNumber_initial]
  compute_coefficients

private lemma rhs_at_three :
    (pellNumber 4 : ℤ) - fibStep 3 6 - fibStep 3 5 + 2 * fibStep 2 5 = 2 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hp : pellNumber 4 = 12 := by
    have h₂ := pellNumber_succ_succ 0
    have h₃ := pellNumber_succ_succ 1
    have h₄ := pellNumber_succ_succ 2
    norm_num [pellNumber_initial] at h₂ h₃ h₄
    norm_num [h₂, h₃] at h₄
    exact h₄
  have hc (m n : ℕ) : (fibStep m n : ℚ) = coeff n (fibStepGF m) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using (coeff_X_pow_mul_fibStepGF m 0 n).symm
  norm_num [hp, hc]
  compute_coefficients

-- Client: the theorem gives the same independently computed value.
example : 2 * compProdSum (fun i k => ![fun t => (pellNumber t : ℤ), fibStep 2, fibStep 3] i k) 3 =
    2 :=
  (two_mul_compProdSum_pell_fib_trib 3).trans rhs_at_three

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTrib
