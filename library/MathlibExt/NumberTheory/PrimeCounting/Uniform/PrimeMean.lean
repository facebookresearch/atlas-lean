/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.ExponentialEstimate
public import Mathlib.NumberTheory.Chebyshev

/-!
# Removing higher prime powers from the first mean

The Riesz weight is between zero and one. Thus removing all nonprime
terms costs at most the difference of the global Chebyshev functions.
-/

open ArithmeticFunction vonMangoldt Filter Finset PerronKernel Real
noncomputable section

namespace Chebyshev

variable {q : ℕ}

/-- For any natural modulus $q$ and class $r$ modulo $q$, give a natural number $n$ weight
$\log n$ if it is prime and belongs to $r$, and zero otherwise. -/
@[expose] public def primeClassWeight (r : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then residueClass r n else 0

public lemma primeClassWeight_nonneg (r : ZMod q) (n : ℕ) : 0 ≤ primeClassWeight r n := by
  unfold primeClassWeight
  split
  · exact residueClass_nonneg r n
  · exact le_rfl

private lemma mean_sub_le (r : ZMod q) {x : ℝ} (hx : 0 < x) :
    |firstMean (primeClassWeight r) x - firstMean (residueClass r) x| ≤ psi x - theta x := by
  rw [firstMean, firstMean, Nat.range_succ_eq_Icc_zero, ← sum_sub_distrib,
    psi_eq_sum_Icc, theta_eq_sum_Icc, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
  unfold primeClassWeight
  split_ifs with h
  · rw [vonMangoldt_apply_prime h, sub_self, sub_self, abs_zero]
  have hu := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hn).2
  have hl : 0 ≤ 1 - n / x := sub_nonneg.mpr (div_le_one_of_le₀ hu hx.le)
  rw [zero_mul, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (residueClass_nonneg r n) hl),
    sub_zero]
  exact (mul_le_of_le_one_right (residueClass_nonneg r n)
    (sub_le_self _ (by positivity))).trans (residueClass_le r n)

/-- If $x>0$, $\log x ≥ 4$, and $a ≤ 1$, then $\sqrt x ≤ x\exp(-a\sqrt{\log x})$. -/
public lemma sqrt_le_mul_exp {x a : ℝ} (hx : 0 < x) (hl : 4 ≤ Real.log x) (ha : a ≤ 1) :
    √x ≤ x * exp (-a * √(Real.log x)) := by
  rw [← log_le_log_iff (sqrt_pos.mpr hx) (by positivity), log_sqrt hx.le,
    log_mul hx.ne' (exp_pos _).ne', log_exp]
  have h : 2 ≤ √(Real.log x) := le_sqrt_of_sq_le (by linarith)
  nlinarith [sq_sqrt (by linarith : 0 ≤ Real.log x), mul_le_mul_of_nonneg_right ha
    (sqrt_nonneg (Real.log x))]

/-- For each $B>0$ there are $0<a ≤ 1$ and $K>0$ such that for all sufficiently large real
$x$, every positive $q ≤ (\log x)^B$, and every unit class $r$ modulo $q$, $x$ times the first
mean of `primeClassWeight r` differs from $x^2/(2φ(q))$ by at most $Kx^2\exp(-a\sqrt{\log
x})$. -/
public theorem exists_primeMean_error {B : ℝ} (hB : 0 < B) :
    ∃ a K : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ} [NeZero n], (n : ℝ) ≤ Real.log x ^ B → ∀ r : ZMod n, IsUnit r →
        |x * firstMean (primeClassWeight r) x - x ^ 2 / (2 * n.totient)| ≤
          K * x ^ 2 * exp (-a * √(Real.log x)) := by
  obtain ⟨a, C, ha, hu, hc, h⟩ := exists_firstMean_error hB
  obtain ⟨D, hd⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨a, |D| + C, ha, hu, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop 4)] with x hx hp hl
  intro n _ hn r hr
  have he := hx hn r hr
  have hm : |firstMean (primeClassWeight r) x - firstMean (residueClass r) x| ≤
      |D| * (x * exp (-a * √(Real.log x))) :=
    (mean_sub_le r hp).trans ((hd x).trans (mul_le_mul (le_abs_self _)
      (sqrt_le_mul_exp hp hl hu) (sqrt_nonneg _) (abs_nonneg _)))
  rw [show x ^ 2 / (2 * n.totient) = x * (x / (2 * n.totient)) by ring,
    ← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ (firstMean (residueClass r) x) _).trans
    (add_le_add hm he)) hp.le).trans_eq ?_
  ring

end Chebyshev
