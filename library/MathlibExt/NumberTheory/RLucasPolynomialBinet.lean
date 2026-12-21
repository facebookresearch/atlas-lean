/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RFibonacciPolynomialBinet
public import MathlibExt.NumberTheory.RLucasPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binet formula for the r-Lucas polynomials

The Lucas sequence is a difference of two consecutive Fibonacci-type sequences. Lagrange
interpolation supplies the zeroth root moment, completing the existing positive-index Binet
formula even when the characteristic polynomial has a simple zero root.
When the characteristic polynomial instead has one double zero `α ≠ 0` and `r - 1` distinct
simple zeros, the same difference turns the double-zero r-Fibonacci formula into the r-Lucas
formula at every positive index, and the r-Lucas recurrence at index `r` gives index zero,
since `y ≠ 0` there.
Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences Linked
with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, Theorem 1.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

private theorem rFibonacciPolynomial_power_le {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (j : ℕ) (hj : j ≤ r) :
    rFibonacciPolynomial r x y (j + 1) = x ^ j := by
  rcases lt_or_eq_of_le hj with h | h
  · exact rFibonacciPolynomial_succ_of_lt x y h
  · subst j
    have hu : rFibonacciPolynomial r x y r = x ^ (r - 1) := by
      simpa only [Nat.sub_add_cancel hr] using
        rFibonacciPolynomial_succ_of_lt (r := r) (n := r - 1) x y (by omega)
    rw [rFibonacciPolynomial_succ_of_le x y le_rfl, Nat.sub_self,
      rFibonacciPolynomial_zero, mul_zero, add_zero, hu, ← pow_succ', Nat.sub_add_cancel hr]

/-- Let $x,y$ belong to a field and let $r,s$ be natural numbers with $r\ge 1$.
Writing $U_n$ for the $r$-Fibonacci polynomial at $(x,y)$ and $V_n$ for its Lucas companion
with parameter $s$, every natural number $n$ satisfies $V_n=(s+1)U_{n+1}-s x U_n$. -/
theorem rLucasPolynomial_eq_fibonacci_difference {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) (x y : K) (n : ℕ) :
    rLucasPolynomial r s x y n =
      (s + 1) * rFibonacciPolynomial r x y (n + 1) - s * x * rFibonacciPolynomial r x y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [rLucasPolynomial_zero, rFibonacciPolynomial_zero,
        rFibonacciPolynomial_succ_of_lt x y (by omega : 0 < r)]
    | succ k =>
      by_cases hk : k < r
      · rw [rLucasPolynomial_succ_of_lt s x y hk,
          rFibonacciPolynomial_power_le hr x y (k + 1) (by omega),
          rFibonacciPolynomial_power_le hr x y k (by omega), pow_succ']
        ring
      · have hkr : r ≤ k := Nat.le_of_not_gt hk
        rw [rLucasPolynomial_succ_of_le s x y hkr, ih k (by omega), ih (k - r) (by omega),
          rFibonacciPolynomial_succ_of_le (n := k + 1) x y (by omega),
          rFibonacciPolynomial_succ_of_le (n := k) x y hkr]
        rw [show k + 1 - r = k - r + 1 by omega]
        ring

private theorem fibonacci_binet_zero {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = ∏ k, (X - C (α k))) :
    ∑ k, (1 : K) / ((r + 1) * α k - r * x) = 0 := by
  classical
  have hnodal : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) =
      Lagrange.nodal Finset.univ α := hP
  let d (k : Fin (r + 1)) : K := ∏ j ∈ Finset.univ.erase k, (α k - α j)
  have hweight (k : Fin (r + 1)) :
      d k = α k ^ (r - 1) * (((r : K) + 1) * α k - r * x) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := α)
      (Finset.mem_univ k)
    rw [← hnodal, Lagrange.eval_nodal] at h
    rw [← show _ = d k from h]
    simp only [derivative_sub, derivative_X_pow_succ, derivative_C_mul_X_pow, derivative_C,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hp : α k ^ r = α k ^ (r - 1) * α k := by
      simpa only [Nat.sub_add_cancel hr] using pow_succ (α k) (r - 1)
    rw [hp]
    ring
  have hne (k : Fin (r + 1)) : α k ^ (r - 1) ≠ 0 := by
    have hd : d k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hα he).symm)
    rw [hweight] at hd
    exact (mul_ne_zero_iff.mp hd).1
  have hz : (∑ k, α k ^ (r - 1) / d k) = 0 := by
    have h := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn
      (P := (X : K[X]) ^ (r - 1)) (by
        simpa only [degree_X_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
          WithBot.coe_lt_coe] using (by omega : r - 1 < r + 1))
    simpa only [d, eval_pow, eval_X, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, coeff_X_pow, ite_eq_right (by omega : r ≠ r - 1)] using h.symm
  calc
    _ = ∑ k, α k ^ (r - 1) / d k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hweight]
      simpa only [mul_one, Nat.cast_add, Nat.cast_one] using
        (mul_div_mul_left (1 : K) (((r : K) + 1) * α k - r * x) (hne k)).symm
    _ = 0 := hz

private theorem fibonacci_binet_all {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (X ^ (r + 1) - C x * X ^ r - C y : K[X]) = ∏ k, (X - C (α k))) (n : ℕ) :
    rFibonacciPolynomial r x y n = ∑ k, α k ^ n / ((r + 1) * α k - r * x) := by
  cases n with
  | zero =>
    simpa only [rFibonacciPolynomial_zero, pow_zero] using
      (fibonacci_binet_zero hr x y α hα hP).symm
  | succ n => exact rFibonacciPolynomial_eq_sum_roots hr x y α hα hP n

/-- **Binet formula for the $r$-Lucas polynomials (distinct zeros).** Let $K$ be a field, let
$r \ge 1$ and $s$ be natural numbers, and let $x, y \in K$. Suppose that
$t^{r+1} - x t^r - y = \prod_{k=0}^{r} (t - \alpha_k)$ in $K[t]$, where
$\alpha_0, \dots, \alpha_r \in K$ are pairwise distinct. Then for every $n \ge 0$ the
$r$-Lucas polynomials of type $s$ satisfy
$$V^{(r,s)}_n(x, y) = \sum_{k=0}^{r} \frac{\alpha_k^n ((s+1)\alpha_k - s x)}{(r+1)\alpha_k - r x}.$$

The paper takes $1 \le s \le r$; the identity holds for every $s$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
theorem rLucasPolynomial_eq_sum_roots {K : Type*} [Field K] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) (x y : K) (α : Fin (r + 1) → K) (hα : Function.Injective α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = ∏ k, (Polynomial.X - Polynomial.C (α k))) (n : ℕ) :
    rLucasPolynomial r s x y n
      = ∑ k, α k ^ n * ((s + 1) * α k - s * x) / ((r + 1) * α k - r * x) := by
  rw [rLucasPolynomial_eq_fibonacci_difference hr,
    fibonacci_binet_all hr x y α hα hP (n + 1), fibonacci_binet_all hr x y α hα hP n,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/-- **Binet formula for the $r$-Lucas polynomials (one double zero).** Let $K$ be a field of
characteristic zero, let $r \ge 1$ and $s$ be natural numbers, and let $x, y, \alpha \in K$ with
$\alpha \ne 0$. Suppose that $t^{r+1} - x t^r - y = (t - \alpha)^2 \tilde P(t)$ in $K[t]$, where
$\tilde P(t) = \prod_{k=1}^{r-1} (t - \beta_k)$ for pairwise distinct
$\beta_1, \dots, \beta_{r-1} \in K$, all different from $\alpha$. Then for every $n \ge 0$ the
$r$-Lucas polynomials of type $s$ satisfy
$$V^{(r,s)}_n(x, y) = \frac{\alpha^{n+r-1}}{\tilde P(\alpha)} \left( n \, \frac{r-s}{r} + r +
\frac{s}{r} - \alpha \, \frac{r-s}{r} \, \frac{\tilde P'(\alpha)}{\tilde P(\alpha)} \right) +
\sum_{k=1}^{r-1} \frac{\beta_k^n ((s+1) \beta_k - s x)}{(r+1) \beta_k - r x}.$$

The statement over an arbitrary field of characteristic zero is proved here. The paper's hypothesis
$y = -\frac{1}{r} \left( \frac{rx}{r+1} \right)^{r+1}$ (which makes
$\alpha = rx/(r+1)$ the double zero) is replaced by the factorization it yields. The paper takes
$1 \le s \le r$; the identity holds for every $s$. The hypothesis $\alpha \ne 0$ is added: for
$r = 2$, $y = 0$ the factorization $t^2 (t - x)$ has $\alpha = 0$ and the formula fails at $n = 0$
(for $x = s = 1$: $V_0 = 2$, right side $1$). In the paper's setting $\alpha = rx/(r+1)$ with
$x \ne 0$, so $\alpha \ne 0$; the only other $\alpha = 0$ case, $r = 1$, $x = y = 0$, is dropped.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
theorem rLucasPolynomial_eq_of_double_root {K : Type*} [Field K]
    [CharZero K] {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (x y α : K) (hα : α ≠ 0) (β : Fin (r - 1) → K)
    (hβ : Function.Injective β) (hβα : ∀ k, β k ≠ α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = (Polynomial.X - Polynomial.C α) ^ 2 *
        ∏ k, (Polynomial.X - Polynomial.C (β k))) (n : ℕ) :
    rLucasPolynomial r s x y n
      = α ^ (n + r - 1) / (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α *
          (n * ((r - s) / r) + (r + s / r) - α * ((r - s) / r) *
            (Polynomial.derivative (∏ k, (Polynomial.X - Polynomial.C (β k)))).eval α /
              (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α)
        + ∑ k, β k ^ n * ((s + 1) * β k - s * x) / ((r + 1) * β k - r * x) := by
  set Q : K[X] := ∏ k, (X - C (β k)) with hQ
  have hQα : Q.eval α ≠ 0 := by
    rw [hQ, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      simpa [sub_eq_zero] using (hβα k).symm
  have hr0 : (r : K) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  -- The double zero `α` is a zero of the characteristic polynomial and of its derivative.
  have hPα : α ^ (r + 1) - x * α ^ r - y = 0 := by
    simpa using congrArg (eval α) hP
  have hP'α : eval α (derivative (X ^ (r + 1) - C x * X ^ r - C y : K[X])) = 0 := by
    rw [hP]
    simp [derivative_mul, pow_two]
  have hxα : ((r : K) + 1) * α = r * x := by
    simp only [derivative_sub, derivative_X_pow_succ, derivative_C_mul_X_pow, derivative_C,
      sub_zero, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hP'α
    have hpow : α ^ r = α ^ (r - 1) * α := by
      simpa only [Nat.sub_add_cancel hr] using pow_succ α (r - 1)
    have h : α ^ (r - 1) * (((r : K) + 1) * α - r * x) = 0 := by
      rw [← hP'α, hpow]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hα))
  have hy : y ≠ 0 := by
    intro hy0
    have h : α ^ r * (α - x) = 0 := by
      rw [← hPα, hy0, pow_succ]
      ring
    have hax : α = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hα))
    rw [← hax] at hxα
    exact hα (by linear_combination hxα)
  -- Each `β k` is a zero of the characteristic polynomial.
  have hPβ (k : Fin (r - 1)) : β k ^ (r + 1) = x * β k ^ r + y := by
    have h := congrArg (eval (β k)) hP
    have hQk : Q.eval (β k) = 0 := by
      rw [hQ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [eval_mul, hQk, mul_zero] at h
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
    linear_combination h
  have hx : x = ((r : K) + 1) * α / r := by
    field_simp
    linear_combination -hxα
  have hy' : y = α ^ (r + 1) - x * α ^ r := by linear_combination -hPα
  -- The two parts of the right side, as functions of the index.
  let c : ℕ → K := fun m => m * ((r - s) / r) + (r + s / r) -
    α * ((r - s) / r) * (derivative Q).eval α / Q.eval α
  let a : ℕ → K := fun m => α ^ (m + r - 1) / Q.eval α * c m
  let b : ℕ → K := fun m => ∑ k, β k ^ m * ((s + 1) * β k - s * x) / ((r + 1) * β k - r * x)
  -- Positive indices: the Lucas polynomial is a difference of two r-Fibonacci polynomials.
  have hpos (j : ℕ) : rLucasPolynomial r s x y (j + 1) = a (j + 1) + b (j + 1) := by
    rw [rLucasPolynomial_eq_fibonacci_difference hr s x y (j + 1),
      rFibonacciPolynomial_eq_of_double_root hr x y α β hβ hβα hP (j + 1),
      rFibonacciPolynomial_eq_of_double_root hr x y α β hβ hβα hP j, ← hQ]
    have hsum : ((s : K) + 1) * ∑ k, β k ^ (j + 1 + 1) / ((r + 1) * β k - r * x)
        - s * x * ∑ k, β k ^ (j + 1) / ((r + 1) * β k - r * x) = b (j + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring
    have hpow : α ^ (j + 1 + r - 1) = α ^ (j + r - 1) * α := by
      rw [show j + 1 + r - 1 = j + r - 1 + 1 by omega, pow_succ]
    have halpha : ((s : K) + 1) * (α ^ (j + 1 + r - 1) / Q.eval α *
          ((↑(j + 1) + r : K) - α * (derivative Q).eval α / Q.eval α))
        - s * x * (α ^ (j + r - 1) / Q.eval α *
          ((j + r : K) - α * (derivative Q).eval α / Q.eval α)) = a (j + 1) := by
      simp only [a, c]
      rw [hpow, hx]
      push_cast
      field_simp
      ring
    linear_combination halpha + hsum
  -- Both parts satisfy the r-Lucas recurrence at index `r`.
  have hreca : a (r + 1) = x * a r + y * a 0 := by
    simp only [a, c]
    have hp1 : α ^ (r + 1 + r - 1) = α ^ (r - 1) * α ^ (r - 1) * α * α := by
      rw [← pow_add, ← pow_succ, ← pow_succ]
      congr 1
      omega
    have hp2 : α ^ (r + r - 1) = α ^ (r - 1) * α ^ (r - 1) * α := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have hp3 : α ^ (r + 1) = α ^ (r - 1) * α * α := by
      rw [← pow_succ, ← pow_succ]
      congr 1
      omega
    have hp4 : α ^ r = α ^ (r - 1) * α := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hy', hp1, hp2, hp3, hp4, zero_add, hx]
    push_cast
    field_simp
    ring
  have hrecb : b (r + 1) = x * b r + y * b 0 := by
    simp only [b]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hPβ k]
    ring
  -- Index zero: the recurrence at index `r` determines it, since `y ≠ 0`.
  have hzero : rLucasPolynomial r s x y 0 = a 0 + b 0 := by
    have hV := rLucasPolynomial_succ_of_le (r := r) (n := r) s x y le_rfl
    rw [Nat.sub_self] at hV
    have h1 := hpos r
    have h2 : rLucasPolynomial r s x y r = a r + b r := by
      simpa only [Nat.sub_add_cancel hr] using hpos (r - 1)
    apply mul_left_cancel₀ hy
    linear_combination -hV + h1 - x * h2 + hreca + hrecb
  change rLucasPolynomial r s x y n = a n + b n
  cases n with
  | zero => exact hzero
  | succ j => exact hpos j

end MetaMathlibExt
