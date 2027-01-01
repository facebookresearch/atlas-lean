/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Explicit formulas for Stirling numbers of the second kind

This file gives the finite-difference formula for Stirling numbers of the second kind and
the exponential generating function for a shifted column.
-/

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

private theorem pow_eq_sum_stirlingSecond_mul_factorial_choose (t n : ℕ) :
    (n : ℝ) ^ t = ∑ l ∈ Finset.range (t + 1),
      (Nat.stirlingSecond t l : ℝ) * (l.factorial : ℝ) * (Nat.choose n l : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n t)
  push_cast at h
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] using h

private theorem fwdDiff_iter_pow_zero (t k : ℕ) :
    ((fwdDiff (1 : ℕ))^[k] (fun n : ℕ => (n : ℝ) ^ t)) 0 =
      (Nat.stirlingSecond t k : ℝ) * (k.factorial : ℝ) := by
  have hfun : (fun n : ℕ => (n : ℝ) ^ t) =
      ∑ l ∈ Finset.range (t + 1),
        ((Nat.stirlingSecond t l : ℝ) * (l.factorial : ℝ)) •
          (fun n : ℕ => (Nat.choose n l : ℝ)) := by
    funext n
    rw [pow_eq_sum_stirlingSecond_mul_factorial_choose]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    fwdDiff_iter_choose_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]
  rw [ite_eq_left_iff]
  intro hk
  simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_not_ge hk)]

/--
**Explicit formula for Stirling numbers of the second kind.** Write $S(t,k)$ for the Stirling
numbers of the second kind. For all natural numbers $t$ and $k$,
$$k!\, S(t,k) = \sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j}\, j^t,$$
with the convention $0^0 = 1$.

Source: R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*,
2nd ed., Section 6.1.
-/
public theorem stirlingSecond_mul_factorial_eq_sum (t k : ℕ) :
    (Nat.stirlingSecond t k : ℝ) * (k.factorial : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ t := by
  rw [← fwdDiff_iter_pow_zero t k]
  rw [fwdDiff_iter_eq_sum_shift]
  simp

private theorem stirlingSecond_succ_mul_factorial_eq_sum (n j : ℕ) :
    (Nat.stirlingSecond (n + 1) (j + 1) : ℝ) * (j.factorial : ℝ) =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * ((i : ℝ) + 1) ^ n := by
  -- Restore (j + 1)! to use the explicit formula, then drop its vanishing term at zero.
  apply mul_left_cancel₀ (show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity)
  rw [mul_left_comm, ← Nat.cast_mul, ← Nat.factorial_succ, stirlingSecond_mul_factorial_eq_sum]
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Absorb one factor of i + 1 into the binomial coefficient.
  rw [Nat.add_sub_add_right, pow_succ', mul_assoc, ← mul_assoc _ _ (_ ^ n)]
  rw [← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, Nat.cast_add_one i]
  ac_rfl

private theorem binomial_exp_sum (j : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * Real.exp (((i : ℝ) + 1) * x) =
      Real.exp x * (Real.exp x - 1) ^ j := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul]
  ac_rfl

/--
**Exponential generating function of a shifted Stirling column.** Write $S(n,k)$ for the
Stirling numbers of the second kind. For every natural number $j$ and every real number $x$, the
series
$$\sum_{n=0}^{\infty} S(n+1,j+1)\, \frac{x^n}{n!}$$
converges unconditionally to $e^x (e^x - 1)^j / j!$.

Source: R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*,
2nd ed., Section 7.6 (the column generating function `(e^x - 1)^(j+1)/(j+1)!`, differentiated).
-/
public theorem hasSum_stirlingSecond_succ_egf (j : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ =>
        (Nat.stirlingSecond (n + 1) (j + 1) : ℝ) * (x ^ n / n.factorial))
      (Real.exp x * (Real.exp x - 1) ^ j / j.factorial) := by
  -- Sum the weighted exponential series first, so the common divisor j! stays outside.
  have hs := hasSum_sum (s := Finset.range (j + 1)) fun i _ =>
    (NormedSpace.expSeries_div_hasSum_exp (((i : ℝ) + 1) * x)).mul_left
      ((-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ))
  rw [← binomial_exp_sum, Real.exp_eq_exp_ℝ]
  refine (hs.div_const (j.factorial : ℝ)).congr_fun fun n => ?_
  rw [eq_div_iff (by positivity), mul_right_comm, stirlingSecond_succ_mul_factorial_eq_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_assoc, ← mul_div_assoc]

end MetaMathlibExt
