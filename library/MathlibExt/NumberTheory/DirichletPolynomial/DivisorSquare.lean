/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorSummatoryBound
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square sum for divisor weights

Bound the pointwise square by the Dirichlet convolution of the divisor count with itself,
then use the summatory estimate in one variable and the harmonic estimate in the other.
-/

namespace MetaMathlibExt.DirichletPolynomial

open Finset

/-- **Second moment of the divisor count.** For a natural number $N$, the squared numbers of
positive divisors of the integers from $1$ to $N$ sum to at most $N(1+\log N)^3$. -/
public theorem sum_card_divisors_sq_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ N * (1 + Real.log N) ^ 3 := by
  let τ : ArithmeticFunction ℝ := ⟨fun n ↦ (n.divisors.card : ℝ), by simp⟩
  have hτ (n : ℕ) : τ n = n.divisors.card := rfl
  have he (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_add_one_left_eq_Ioc 0 n
  have ht (n : ℕ) : (τ n) ^ 2 ≤ (τ * τ) n := by
    rw [ArithmeticFunction.mul_apply]
    calc
      _ = ∑ _p ∈ n.divisorsAntidiagonal, τ n := by
        rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors, card_map, sq, hτ]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, hτ, hτ, hτ]
        exact_mod_cast card_divisors_mul_le p.1 p.2
  have hlog : 0 ≤ Real.log N := by
    rcases N.eq_zero_or_pos with h | h
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast h)
  change ∑ n ∈ Icc 1 N, τ n ^ 2 ≤ _
  refine (sum_le_sum (fun n _ ↦ ht n)).trans ?_
  rw [he, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp_rw [← he, hτ]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, N * (1 + Real.log N) * ((n.divisors.card : ℝ) ^ 1 / n) := by
      apply sum_le_sum
      intro n hn
      have hdiv := Nat.div_pos (mem_Icc.mp hn).2 (mem_Icc.mp hn).1
      have hl := Real.log_le_log (by exact_mod_cast hdiv : 0 < ((N / n : ℕ) : ℝ))
        (by exact_mod_cast Nat.div_le_self N n : ((N / n : ℕ) : ℝ) ≤ N)
      refine (mul_le_mul_of_nonneg_left (sum_card_divisors_le (N / n)) (by positivity)).trans ?_
      rw [show (N : ℝ) * (1 + Real.log N) * ((n.divisors.card : ℝ) ^ 1 / n) =
        n.divisors.card * (N / (n : ℝ) * (1 + Real.log N)) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hq := Real.log_nonneg (by exact_mod_cast hdiv : (1 : ℝ) ≤ ((N / n : ℕ) : ℝ))
      have hd : ((N / n : ℕ) : ℝ) ≤ N / (n : ℝ) := Nat.cast_div_le
      exact mul_le_mul hd (add_le_add_right hl 1) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le 1 N) (by positivity)).trans_eq ?_
      ring

end MetaMathlibExt.DirichletPolynomial
