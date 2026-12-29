/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The binomial (Hurwitz) product of formal power series

`binomialProduct A B` is the power series whose `n`-th coefficient is the binomial convolution
`∑_{k ≤ n} binom(n, k) a_k b_{n-k}` of the coefficients of `A` and `B` (the product of the
corresponding exponential generating functions, read back as ordinary series). For rational
coefficients, `coeff_mul_egf` computes the coefficients of a product of exponential generating
functions directly, and `exp_rat_eq_mk` writes the exponential series as one.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, equation (1).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Binomial (Hurwitz) product of power series.** Let $K$ be a commutative ring. The binomial
product of formal power series $A = \sum_n a_n X^n$ and $B = \sum_n b_n X^n$ in $K[[X]]$ is the
power series $\sum_n c_n X^n$ with $c_n = \sum_{k=0}^{n} \binom{n}{k} a_k b_{n-k}$.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, equation (1). -/
public noncomputable def binomialProduct {K : Type*} [CommRing K] (A B : PowerSeries K) :
    PowerSeries K :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1),
    (n.choose k : K) * PowerSeries.coeff k A * PowerSeries.coeff (n - k) B

/-- **Coefficients of the binomial product.** Let $K$ be a commutative ring and let
$A = \sum_n a_n X^n$ and $B = \sum_n b_n X^n$ be formal power series over $K$. For every natural
number $n$, the coefficient of $X^n$ in the binomial product of $A$ and $B$ is
$\sum_{k=0}^{n} \binom{n}{k} a_k b_{n-k}$.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, equation (1). -/
public theorem coeff_binomialProduct {K : Type*} [CommRing K] (A B : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (binomialProduct A B) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * PowerSeries.coeff k A * PowerSeries.coeff (n - k) B := by
  simp [binomialProduct]

/-- **Constant coefficient of the binomial product.** Let $K$ be a commutative ring. For formal
power series $A$ and $B$ over $K$, the constant coefficient of the binomial product of $A$ and
$B$ is the product of the constant coefficients of $A$ and $B$.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, equation (1). -/
public theorem constantCoeff_binomialProduct {K : Type*} [CommRing K] (A B : PowerSeries K) :
    PowerSeries.coeff 0 (binomialProduct A B) = PowerSeries.coeff 0 A * PowerSeries.coeff 0 B := by
  simp [binomialProduct]

/-- **Coefficients of a product of exponential generating functions.** For sequences $f$ and
$g$ of rationals and every natural number $n$, the coefficient of $X^n$ in
$\left(\sum_k f_k X^k / k!\right) \left(\sum_k g_k X^k / k!\right)$ is
$\frac{1}{n!} \sum_{k=0}^{n} \binom{n}{k} f_k g_{n-k}$, the binomial convolution of $f$ and $g$
divided by $n!$. -/
theorem coeff_mul_egf (f g : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n
      (PowerSeries.mk (fun k => f k / (k.factorial : ℚ)) *
        PowerSeries.mk (fun k => g k / (k.factorial : ℚ))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * f k * g (n - k)) /
        (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i _ * PowerSeries.coeff j _) n,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [PowerSeries.coeff_mk]
  have hkn : k ≤ n := by omega
  have hchoose : ((n.choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) *
      ((((n - k).factorial : ℕ)) : ℚ) = ((n.factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hd1 : ((k.factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hd2 : ((((n - k).factorial : ℕ)) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hfact : ((n.factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  linear_combination (-(f k * g (n - k))) * hchoose

/-- **The exponential series over the rationals.** The exponential power series over $\mathbb{Q}$
is $\sum_k X^k / k!$, the exponential generating function of the constant sequence $1$. -/
theorem exp_rat_eq_mk : PowerSeries.exp ℚ =
    PowerSeries.mk fun k => 1 / (k.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_mk, Algebra.algebraMap_self_apply]

end

end MetaMathlibExt
