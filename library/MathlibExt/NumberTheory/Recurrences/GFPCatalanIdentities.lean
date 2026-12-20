/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Data.Nat.Choose.AlternatingRowSums
public import MathlibExt.Data.Nat.Choose.AlternatingShiftedSum
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
public import MathlibExt.NumberTheory.Recurrences.EvenBinomialAlternatingSum
public import MathlibExt.NumberTheory.Recurrences.FibonacciStewartIntegral
public import MathlibExt.NumberTheory.Recurrences.FloorPowBinomialSum
public import MathlibExt.NumberTheory.Recurrences.GFPFibCatalan
public import MathlibExt.NumberTheory.Recurrences.GFPFibIntegral
public import MathlibExt.NumberTheory.Recurrences.GFPFibSumChoose
public import MathlibExt.NumberTheory.Recurrences.GFPLucasCatalan
public import MathlibExt.NumberTheory.Recurrences.OddBinomialAlternatingSum
public import MathlibExt.NumberTheory.Recurrences.WebbParberryBinomial
public import MathlibExt.NumberTheory.Recurrences.SignedFibonacciBinomialIntegral
public import MathlibExt.NumberTheory.Recurrences.GFPCatalanIdentitiesSectionBinomialSumGeneratingFunction
public import MathlibExt.NumberTheory.Recurrences.GFPCatalanIdentitiesGfpFibBinomialSumEqIntegral

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binomial expansion of Lucas-type generalized Fibonacci polynomials

`gfp_lucas_eq_sum_choose` gives the explicit sum for the scaled Lucas-type sequence.
-/

namespace MetaMathlibExt

open Polynomial Finset

section Helpers

-- The two Fibonacci-type terms account for the two parts of each Lucas coefficient.
private theorem scaled_lucas_eq {α p₀ : ℤ} (hα : α * p₀ = 2) {p₁ d : ℤ[X]}
    (hd : d = C α * p₁) (g : ℤ[X]) (m : ℕ) :
    C α * generalizedFibonacciPolynomial (C p₀) p₁ d g (m + 1) =
      generalizedFibonacciPolynomial 0 1 d g (m + 2) +
        g * generalizedFibonacciPolynomial 0 1 d g m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hd]
  | one =>
    have hzero : C α * C p₀ = (2 : ℤ[X]) := by
      rw [← map_mul, hα, map_ofNat]
    change C α * generalizedFibonacciPolynomial (C p₀) p₁ d g 2 =
      generalizedFibonacciPolynomial 0 1 d g 3 + g * generalizedFibonacciPolynomial 0 1 d g 1
    rw [generalizedFibonacciPolynomial_add_two (C p₀) p₁ d g 0,
      generalizedFibonacciPolynomial_add_two 0 1 d g 1,
      generalizedFibonacciPolynomial_add_two 0 1 d g 0]
    simp only [Nat.zero_add, generalizedFibonacciPolynomial_zero,
      generalizedFibonacciPolynomial_one, mul_add, mul_left_comm (C α) d,
      mul_left_comm (C α) g, ← hd, hzero]
    ring
  | more m ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two (C p₀) p₁ d g (m + 1), mul_add,
      mul_left_comm (C α) d, mul_left_comm (C α) g, ih₀, ih₁]
    rw [generalizedFibonacciPolynomial_add_two 0 1 d g (m + 2),
      generalizedFibonacciPolynomial_add_two 0 1 d g m]
    ring

private theorem lucasCoeff {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    n * (n - i).choose i / (n - i) = (n - i).choose i + (n - i - 1).choose (i - 1) := by
  have hchoose : (n - i) * (n - i - 1).choose (i - 1) = (n - i).choose i * i := by
    simpa only [show n - i - 1 + 1 = n - i by omega, show i - 1 + 1 = i by omega] using
      Nat.add_one_mul_choose_eq (n - i - 1) (i - 1)
  have hmul : n * (n - i).choose i =
      (n - i) * ((n - i).choose i + (n - i - 1).choose (i - 1)) := by
    rw [Nat.mul_add, hchoose, Nat.mul_comm ((n - i).choose i) i, ← Nat.add_mul,
      Nat.sub_add_cancel hin.le]
  rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < n - i)]

end Helpers

@[expose] public section

/-- **Explicit formula for Lucas-type generalized Fibonacci polynomials.** Let $\alpha$ and $p_0$
be integers with $\alpha p_0 = 2$, let $p_1$ and $g$ be polynomials with integer coefficients, and
put $d = \alpha p_1$. Let $L_n$ be the generalized Fibonacci polynomials defined by $L_0 = p_0$,
$L_1 = p_1$ and $L_{n+2} = d L_{n+1} + g L_n$. Then for every $n \ge 1$, writing
$c_i = \lfloor n \binom{n-i}{i} / (n-i) \rfloor$,
$$\alpha L_n = \sum_{i=0}^{\lfloor n/2 \rfloor} c_i \, d^{n-2i} g^i.$$

The quotient $n \binom{n-i}{i} / (n-i)$ is always an integer, so the floor does not change it;
the source writes the coefficient as $\frac{n}{n-i} \binom{n-i}{i}$ and quotes the formula from
Flórez and Saunders.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Lemma 3.1 (2) (`fq-2024-florez11012023-lem-3.1`). -/
public theorem gfp_lucas_eq_sum_choose {α p₀ : ℤ} (hα : α * p₀ = 2) {p₁ d : ℤ[X]}
    (hd : d = C α * p₁) (g : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    C α * generalizedFibonacciPolynomial (C p₀) p₁ d g n =
      ∑ i ∈ range (n / 2 + 1),
        ((n * (n - i).choose i / (n - i) : ℕ) : ℤ[X]) * d ^ (n - 2 * i) * g ^ i
    := by
  obtain rfl | hn := eq_or_lt_of_le hn
  · norm_num [hd, sum_range_succ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [scaled_lucas_eq hα hd g (m + 1), gfp_fib_eq_sum_choose d g (n := m + 3) (by omega),
    gfp_fib_eq_sum_choose d g (n := m + 1) (by omega)]
  rw [show (m + 3 - 1) / 2 = (m + 2) / 2 by omega,
    show (m + 1 - 1) / 2 + 1 = (m + 2) / 2 by omega]
  rw [sum_range_succ', sum_range_succ', mul_sum, add_right_comm, ← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    have hi' : i + 1 < m + 2 := by
      have := mem_range.mp hi
      omega
    rw [lucasCoeff (by omega : 0 < i + 1) hi', Nat.cast_add,
      show m + 3 - (i + 1) - 1 = m + 2 - (i + 1) by omega,
      show m + 1 - i - 1 = m + 2 - (i + 1) - 1 by omega,
      show m + 3 - 2 * (i + 1) - 1 = m + 2 - 2 * (i + 1) by omega,
      show m + 1 - 2 * i - 1 = m + 2 - 2 * (i + 1) by omega,
      Nat.add_sub_cancel, pow_succ g]
    ring
  · simp [show m + 3 - 1 = m + 2 by omega, Nat.div_self (by omega : 0 < m + 2)]

end

end MetaMathlibExt
