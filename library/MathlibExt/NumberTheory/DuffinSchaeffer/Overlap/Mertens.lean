/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.NumberTheory.Chebyshev

/-!
# An upper bound of Mertens type for the product of `p / (p - 1)` over primes

The product $\prod_{p \le N} p/(p-1)$ over the primes $p \le N$ is at most a constant multiple of
$\log N$ (F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. 78
(1874), 46–62; see G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*,
Theorems 425 and 429).

## Main results

* `prod_primesLE_div_sub_one_le_mul_log`: the bound.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

-- `log N! = ∑_{d ≤ N} Λ(d) ⌊N / d⌋`.
private theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have hfact : ((N.factorial : ℕ) : ℝ) = ∏ n ∈ Ioc 0 N, (n : ℝ) := by
    rw [← Nat.cast_prod, ← Finset.prod_Ico_id_eq_factorial]
    rfl
  rw [hfact, Real.log_prod (fun n hn ↦ by exact_mod_cast (mem_Ioc.mp hn).1.ne'),
    ← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]

/-- For every positive integer `N`, the sum of `log p / p` over primes
up to `N` is at most `log N + log 4`. -/
theorem sum_primesLE_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p =
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring
  have h2 : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p) ≤
      ∑ p ∈ Nat.primesLE N, ArithmeticFunction.vonMangoldt p * ((N / p : ℕ) : ℝ) +
        ∑ p ∈ Nat.primesLE N, Real.log p := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hp := Nat.prime_of_mem_primesLE hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hfl : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      have h : N ≤ (N / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := N) hp.pos
        rw [add_mul, one_mul]
        exact this.le
      exact_mod_cast h
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    nlinarith
  have h3 : ∑ p ∈ Nat.primesLE N, ArithmeticFunction.vonMangoldt p * ((N / p : ℕ) : ℝ) ≤
      Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun d _ _ ↦ ?_
    · have := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨this.2.pos, this.1⟩
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have h4 : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast N.factorial_pos)
      (by exact_mod_cast Nat.factorial_le_pow N)
  have h5 : ∑ p ∈ Nat.primesLE N, Real.log p ≤ Real.log 4 * N := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have h6 : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤
      N * (Real.log N + Real.log 4) := by
    rw [h1]
    linarith
  exact le_of_mul_le_mul_left h6 hN0

-- Discrete partial summation against `1 / log`, run as an induction on `N`.
private theorem sum_inv_sub_one_sub_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) -
        (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N + 1 / N ≤
      Real.log (Real.log N) - Real.log (Real.log 2) + Real.log 4 / Real.log 2 -
        Real.log 4 / Real.log N + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by
      ext p
      simp only [Nat.mem_primesLE, mem_singleton]
      constructor
      · rintro ⟨h, hp⟩
        interval_cases p
        · exact absurd hp Nat.not_prime_zero
        · exact absurd hp Nat.not_prime_one
        · rfl
      · rintro rfl
        exact ⟨le_rfl, Nat.prime_two⟩
    have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [h2, sum_singleton, sum_singleton]
    have e : Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ) = 1 / 2 := by
      push_cast
      field_simp
    rw [e]
    norm_num
  | succ N hN ih =>
    have hsplit : ∀ f : ℕ → ℝ, ∑ p ∈ Nat.primesLE (N + 1), f p =
        ∑ p ∈ Nat.primesLE N, f p + if (N + 1).Prime then f (N + 1) else 0 := fun f ↦ by
      rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, sum_filter, sum_filter,
        sum_range_succ]
    rw [hsplit, hsplit]
    push_cast
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hx : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hxy : Real.log N < Real.log ((N : ℝ) + 1) := Real.log_lt_log hN0 (by linarith)
    have hy : 0 < Real.log ((N : ℝ) + 1) := hx.trans hxy
    have hAle := sum_primesLE_log_div_le (N := N) (by omega)
    set x := Real.log (N : ℝ) with hxdef
    set y := Real.log ((N : ℝ) + 1) with hydef
    set A := ∑ p ∈ Nat.primesLE N, Real.log p / p with hA
    set S := ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) with hS
    have hlog : 1 - x / y ≤ Real.log y - Real.log x := by
      have := Real.log_le_sub_one_of_pos (div_pos hx hy)
      rw [Real.log_div hx.ne' hy.ne'] at this
      linarith
    have hkey : A / x - A / y ≤ (Real.log y - Real.log x) + (Real.log 4 / x - Real.log 4 / y) := by
      have e1 : A / x - A / y = A * (y - x) / (x * y) := by
        field_simp
      have e2 : (x + Real.log 4) * (y - x) / (x * y) =
          (1 - x / y) + (Real.log 4 / x - Real.log 4 / y) := by
        field_simp
      have : A * (y - x) / (x * y) ≤ (x + Real.log 4) * (y - x) / (x * y) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hAle (by linarith)
      linarith
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN0 (by linarith)
    by_cases hp : (N + 1).Prime
    · simp only [hp, ite_true]
      have e : (N : ℝ) + 1 - 1 = N := by ring
      have e2 : (A + y / ((N : ℝ) + 1)) / y = A / y + 1 / ((N : ℝ) + 1) := by
        field_simp
      rw [e, e2]
      linarith
    · simp only [hp, ite_false, add_zero]
      linarith

/-- **Mertens-type product bound.** There is a constant $C > 0$ such that for every natural number
$N \ge 2$, $\prod_{p \le N} \frac{p}{p - 1} \le C \log N$, the product running over the primes
$p \le N$ (Mertens 1874; Hardy–Wright, Theorem 429). -/
theorem prod_primesLE_div_sub_one_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C * Real.log N := by
  set K := 2 + Real.log 4 / Real.log 2 - Real.log (Real.log 2)
  refine ⟨Real.exp K, Real.exp_pos K, fun N hN ↦ ?_⟩
  have hx : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hA := sum_primesLE_log_div_le (N := N) (by omega)
  have hI := sum_inv_sub_one_sub_le hN
  have hS : ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) ≤ Real.log (Real.log N) + K := by
    have h1 : (∑ p ∈ Nat.primesLE N, Real.log p / p) / Real.log N ≤
        1 + Real.log 4 / Real.log N := by
      rw [div_le_iff₀ hx, add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
      linarith
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  calc ∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ p ∈ Nat.primesLE N, Real.exp (1 / ((p : ℝ) - 1)) := by
        refine prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
        · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          exact div_nonneg (by linarith) (by linarith)
        · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have hne : (p : ℝ) - 1 ≠ 0 := by linarith
          have e : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
            field_simp
            ring
          rw [e]
          exact Real.add_one_le_exp _
    _ = Real.exp (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (Real.log N) + K) := Real.exp_le_exp.mpr hS
    _ = Real.exp K * Real.log N := by rw [Real.exp_add, Real.exp_log hx, mul_comm]

end MathlibExt.NumberTheory.DuffinSchaeffer
