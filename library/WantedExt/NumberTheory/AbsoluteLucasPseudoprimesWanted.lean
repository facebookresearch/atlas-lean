/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimes
public import MathlibExt.NumberTheory.JacobiSymbolDiscriminant
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.ThreePrimeDCarmichael
public import MathlibExt.NumberTheory.ThreePrimeDCarmichaelDivisibility
public import MathlibExt.NumberTheory.UniversalLinearDForm
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesTwoFactorIsDCarmichael
import Mathlib.Tactic.NormNum.LegendreSymbol
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsDCarmichaelIffKorselt
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryThirteenCarmichaelPairsOfPrimeKTuples

namespace MetaMathlibExt

@[expose] public section

/-! ## Absolute Lucas pseudoprimes -/

/-- **$D$-Carmichael numbers are not prime.** For every integer $D$ and every natural number $n$,
if $n$ is a $D$-Carmichael number, then $n$ is not prime.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1. -/
theorem IsDCarmichael.not_prime {D : ℤ} {n : ℕ} (h : IsDCarmichael D n) : ¬ n.Prime :=
  h.2.2.2.1

/-- **$9$ is not a $5$-Carmichael number.** The number $9$ is not a $D$-Carmichael number for
$D = 5$. Indeed, the Jacobi symbol $(5 \mid 9)$ equals $1$, and the Fibonacci sequence
$U(1, -1)$ has $F_8 = 21$, which $9$ does not divide.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1. -/
theorem not_isDCarmichael_five_nine : ¬ IsDCarmichael 5 9 := by
  rintro ⟨-, -, -, -, -, h⟩
  have hc : fibonacciLucasParams.IsCoprime := ⟨1, 0, by simp [fibonacciLucasParams]⟩
  have hj : jacobiSym 5 9 = 1 := by norm_num
  have h9 := h fibonacciLucasParams hc (by simp [fibonacciLucasParams])
    (by simpa [fibonacciLucasParams] using (isCoprime_one_left (x := (9 : ℤ))).neg_left)
  rw [hj, lucasU_fibonacciLucasParams] at h9
  norm_num [Nat.fib_add_two] at h9

/-- **The extended digit sum of $6601$ in base $7$ for $D = 5$.** The base-$7$ expansion is
$6601 = 5 \cdot 7 + 7^2 + 5 \cdot 7^3 + 2 \cdot 7^4$ and the Jacobi symbol is
$\left(\frac{5}{7}\right) = -1$, so the extended digit sum with $D = 5$ is
$s_7(6601) = -5 + 1 - 5 + 2 = -7$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
equation (6) and the example `m = 6601`. -/
theorem lucasDigitSum_five_seven_6601 : lucasDigitSum 5 7 6601 = -7 := by
  have hj : jacobiSym 5 7 = -1 := by norm_num
  norm_num [lucasDigitSum, hj]

/-- **Primary $D$-Carmichael numbers are $D$-Carmichael.** For every integer $D$ and natural
number $n$, if $n$ is a primary $D$-Carmichael number, then $n$ is a $D$-Carmichael number.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 3. -/
theorem IsPrimaryDCarmichael.isDCarmichael {D : ℤ} {n : ℕ} (h : IsPrimaryDCarmichael D n) :
    IsDCarmichael D n :=
  h.1

/-- **$4$ is not a signature Carmichael number.** For every finite sequence $\sigma$ of integers,
$4$ is not a $\sigma$-Carmichael number, because $4$ is not squarefree.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 4. -/
theorem not_isSignatureCarmichael_four (σ : List ℤ) : ¬ IsSignatureCarmichael σ 4 := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- **$x(x+1)$ is never a universal form.** For every integer $D$ and every finite sequence
$\sigma$ of integers, the product of the linear factors $x$ and $x + 1$ is not a universal
$D$-form with respect to $\sigma$: since $x(x+1)$ is even for every integer $x$, the prime $2$
divides every value of the product.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1 (definition of a universal `D`-form). -/
theorem not_isUniversalLinearDForm_mul_succ (D : ℤ) (σ : List ℤ) :
    ¬ IsUniversalLinearDForm D σ [(1, 0), (1, 1)] := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, hx⟩ := h 2 Nat.prime_two
  apply hx
  simpa [mul_comm] using (Int.even_mul_succ_self x).two_dvd

/-! ## Results -/

/-- **Chernick-type universal forms for three prime factors.** Let $D$ be an integer and let
$3 < p_1 < p_2 < p_3$ be primes such that $p_1 p_2 p_3$ is $D$-Carmichael, and write
$\varepsilon_i = \left(\frac{D}{p_i}\right)$ for the Jacobi symbols. Let $g$ be the greatest common
divisor of $p_1 - \varepsilon_1$, $p_2 - \varepsilon_2$ and $p_3 - \varepsilon_3$, and let
$c_1, c_2, c_3$ be pairwise coprime integers with $g c_i = p_i - \varepsilon_i$ for each $i$. Then
$$(D c_1^2 c_2 c_3 x + p_1)(D c_1 c_2^2 c_3 x + p_2)(D c_1 c_2 c_3^2 x + p_3)$$
is a universal $D$-form with respect to the signature
$(\varepsilon_1, \varepsilon_2, \varepsilon_3)$.

Being $D$-Carmichael includes the condition $D \equiv 0$ or $1 \pmod 4$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 5 (`integers-2026-A102-thm-5`). -/
public theorem_wanted isUniversalLinearDForm_chernick {D : ℤ} {p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h3 : 3 < p₁)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hC : IsDCarmichael D (p₁ * p₂ * p₃))
    {g c₁ c₂ c₃ : ℤ}
    (hg : g = Int.gcd (Int.gcd (p₁ - jacobiSym D p₁) (p₂ - jacobiSym D p₂))
      (p₃ - jacobiSym D p₃))
    (hc₁ : g * c₁ = p₁ - jacobiSym D p₁) (hc₂ : g * c₂ = p₂ - jacobiSym D p₂)
    (hc₃ : g * c₃ = p₃ - jacobiSym D p₃)
    (hc₁₂ : IsCoprime c₁ c₂) (hc₁₃ : IsCoprime c₁ c₃) (hc₂₃ : IsCoprime c₂ c₃) :
    IsUniversalLinearDForm D [jacobiSym D p₁, jacobiSym D p₂, jacobiSym D p₃]
      [(D * c₁ ^ 2 * c₂ * c₃, p₁), (D * c₁ * c₂ ^ 2 * c₃, p₂), (D * c₁ * c₂ * c₃ ^ 2, p₃)]

end

end MetaMathlibExt
