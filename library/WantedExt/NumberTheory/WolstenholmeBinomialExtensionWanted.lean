/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.AlternatingChooseSums
public import MathlibExt.NumberTheory.HigherOrderHarmonic
public import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtension
public import MathlibExt.NumberTheory.WolstenholmeCongruenceEquivalence
public import MathlibExt.NumberTheory.WolstenholmePairedBinomialCongruence
public import MathlibExt.NumberTheory.WolstenholmePolynomialParts
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeOfNormLe
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeZpowValuation
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCbar
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCprime
public import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSeven

/-!
# Extensions of Wolstenholme's theorem by binomial coefficients

Statements from Kehila's INTEGERS paper on `binom(np, kp)` modulo powers of `p`.
A rational congruence `x ≡ y (mod p^s)` (both sides `p`-integral) is written
`x - y = 0 ∨ s ≤ padicValRat p (x - y)`. The generalized harmonic numbers
`H_{p-1}(s) = ∑_{j=1}^{p-1} j^{-s}` are `higherHarmonic (p - 1) s`, and the
multiple harmonic sum `H_{p-1}(1, 1) = ∑_{1 ≤ i < j ≤ p-1} 1 / (i j)` is written
out with a strict inner range. Where the modulus is `p^{s + v_p(B)}` with an integer
`B`, the congruence is `X = 0 ∨ (B ≠ 0 ∧ s + padicValRat p B ≤ padicValRat p X)`, so
`B = 0` (`v_p(B) = ∞`) demands equality. The higher `p`-adic mean value theorem
`norm_sub_taylor_le_zpow_valuation`, stated over `K = ℚ_p` for an ultrametric normed
`ℚ_p`-space `B`, is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeZpowValuation`. The theorem
`norm_sub_taylor_le_of_norm_le` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionNormSubTaylorLeOfNormLe`. The theorem
`ringChoose_mul_prime_sub_congr_pow_six` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix`. The
theorem `ringChoose_mul_prime_sub_congr_cbar` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCbar`. The
theorem `ringChoose_mul_prime_sub_congr_cprime` is proved in
`MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCprime`.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-! ### Higher `p`-adic mean value theorem -/

/-! ### Explicit congruences modulo `p^3`, ..., `p^7` -/

/-- **The congruence for $\binom{np}{kp}$ modulo $p^4$ via $\binom{2p}{p}$ alone.** Let
$p \ge 7$ be a prime, let $k$ be a natural number and let $n$ be an integer. For an integer $x$
and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and let $v_p$ be the
$p$-adic valuation on $\mathbb{Q}$. Let
$$
X = \binom{np}{kp} - \binom{n}{k} - \frac{nk(n-k)}{4} \binom{n}{k} \left(\binom{2p}{p} - 2\right).
$$
Then either $X = 0$, or $\binom{n}{3} \ne 0$ and $v_p(X) \ge 4 + v_p\big(\binom{n}{3}\big)$; that
is, $X \equiv 0 \pmod{p^{4+v_p(\binom{n}{3})}}$, and $X = 0$ when $\binom{n}{3} = 0$, that is, when
$n \in \{0, 1, 2\}$.

The source prints the modulus $p^{4+v_p(\binom{n}{4})}$, which is false. For $p = 7$ and $k = 1$:
at $n = 3$ one has $\binom{n}{4} = 0$ but $X = 100842 = 6 \cdot 7^5 \ne 0$, and at $n = 52$ one has
$v_7\big(\binom{n}{4}\big) = 2$ but $v_7(X) = 5$. The modulus is corrected here to
$p^{4+v_p(\binom{n}{3})}$, which the source does not state. Its proof replaces $\binom{3p}{p}$ by a
value correct modulo $p^4$, and the coefficient of $\binom{3p}{p}$ is $\binom{n}{3}$ times an
integer, namely $\binom{n-2}{k-1}$ for $k \ge 1$ and $0$ for $k = 0$. The two moduli agree when
$p \nmid n - 3$. The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Theorem 6 and its proof, p. 17, with the modulus
corrected (`integers-2026-A32-thm-6`). -/
public theorem_wanted ringChoose_mul_prime_sub_congr_pow_four_two_mul (p k : ℕ) (n : ℤ)
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (n : ℚ) * k * (n - k) / 4 * C n k * (((2 * p).choose p : ℚ) - 2)
    X = 0 ∨ (C n 3 ≠ 0 ∧ 4 + padicValRat p (C n 3) ≤ padicValRat p X)

end

end MetaMathlibExt
