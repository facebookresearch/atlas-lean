/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.AlternatingHyperharmonic
public import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeII
public import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIAndIII
public import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree
public import MathlibExt.Analysis.Asymptotics.Jakimczuk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.GeneralizedHarmonicGamma
public import MathlibExt.NumberTheory.Harmonic.HyperharmonicAsymptotic
public import MathlibExt.NumberTheory.PowerLogSumAsymptotics
public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIIIsEquivalent
public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPowMulAlternatingHyperharmonicTypeIIIsEquivalent
public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsNthKPrimeFactorsIsEquivalent
public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIsEquivalent
public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumSquarefreeKPrimePowMulAlternatingHyperharmonicTypeIIsEquivalent

/-!
# Sums over primes II (statements)

The remaining statement from Rusen Li, *Sums over Primes II*, concerns mixed products over
squarefree numbers with `k` prime factors. The explicit formulas for the type I and III
generalized alternating hyperharmonic numbers are proved in
`MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIAndIII`.

This module re-exports the asymptotics of `H_n^{(p,r)}` and `H_n^{(p,r,2)}` from
`MathlibExt.NumberTheory.AlternatingHyperharmonic` and that of `H_n^{(p,r,3)}` from
`MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree`.
`sum_primes_pow_mul_alternatingHyperharmonic_typeI_isEquivalent` is proved in
`MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIsEquivalent`.
`sum_primes_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent` is proved in
`MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPrimesPowMulAlternatingHyperharmonicTypeIIIIsEquivalent`.
`sum_pow_mul_alternatingHyperharmonic_typeII_isEquivalent` is proved in
`MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumPowMulAlternatingHyperharmonicTypeIIIsEquivalent`.
`nth_kPrimeFactors_isEquivalent` is proved in
`MathlibExt.NumberTheory.HyperharmonicPrimeSumsNthKPrimeFactorsIsEquivalent`.
`sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent` is proved in
`MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumSquarefreeKPrimePowMulAlternatingHyperharmonicTypeIIsEquivalent`.
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset

@[expose] public section

/-- **The hyperharmonic number $h_2^{(2)}$.** The hyperharmonic number of order $2$ and index $2$
is $h_2^{(2)} = 5/2$.

Indeed $h_2^{(2)} = h_1^{(1)} + h_2^{(1)} = H_1 + H_2 = 1 + 3/2$, where $H_n$ is the $n$-th
harmonic number.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 1 (hyperharmonic numbers `h_n^{(r)}`, after Mező). -/
public theorem hyperharmonic_two_two : hyperharmonic 2 2 = 5 / 2 := by
  simp [hyperharmonic, Finset.sum_Icc_succ_top]
  norm_num

/-- **Li's coefficient $c(0, 0)$.** Li's coefficient $c(0, 0)$ equals $\frac{1}{2}$ (this is the
Bernoulli number $B_1$ in the convention $B_1 = +\frac{1}{2}$).

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public theorem liCoeffC_zero_zero : liCoeffC 0 0 = 1 / 2 := by
  simp [liCoeffC]

/-- **Li's coefficient $d(0, 1)$.** Li's coefficient $d(0, 1)$ equals $1$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public theorem liCoeffD_zero_one : liCoeffD 0 1 = 1 := by
  simp [liCoeffD]

/-- **Li's coefficient $c_1(0, 0)$.** Li's coefficient $c_1(0, 0)$ equals $\frac{1}{2}$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public theorem liCoeffC1_zero_zero : liCoeffC1 0 0 = 1 / 2 := by
  simp [liCoeffC1]

/-- **Li's coefficient $d_1(0, 0)$.** Li's coefficient $d_1(0, 0)$ equals $\frac{1}{2}$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public theorem liCoeffD1_zero_zero : liCoeffD1 0 0 = 1 / 2 := by
  simp [liCoeffD1, liCoeffC1]

/-- **The coefficient $b_1(1, 0, 0, 2)$.** The coefficient $b_1(1, 0, 0, 2)$ of Li's
Definition 5 equals $1$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 5. -/
public theorem liCoeffB1_one_zero_zero_two : liCoeffB1 1 0 0 2 = 1 := by
  simp [liCoeffB1]

/-- **The coefficient $b_1(1, 0, 0, 3)$.** The coefficient $b_1(1, 0, 0, 3)$ of Li's
Definition 5 equals $0$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 5. -/
public theorem liCoeffB1_one_zero_zero_three : liCoeffB1 1 0 0 3 = 0 := by
  simp [liCoeffB1]

/-- **Mixed hyperharmonic product sums over squarefree numbers with $k$ prime factors.** Let
$q_1 \ge 2$ and $q_2, \alpha, \beta, m, k, s, n, r_1, r_2 \ge 1$ be natural numbers. Let
$p_{\ell,k}$ be the $\ell$th ($\ell \ge 1$) squarefree number with exactly $k$ prime factors.
Write $H_\ell^{(q)} = \sum_{j=1}^{\ell} j^{-q}$ and
$\bar H_\ell^{(q)} = \sum_{j=1}^{\ell} (-1)^{j-1} j^{-q}$; let $H_\ell^{(q,1)} = H_\ell^{(q)}$ and
$H_\ell^{(q,r+1)} = \sum_{j=1}^{\ell} H_j^{(q,r)}$, and define $H_\ell^{(q,r,2)}$ by the same
recursion from $H_\ell^{(q,1,2)} = \bar H_\ell^{(q)}$. Let $h_\ell^{(t)}$ be the hyperharmonic
numbers, $h_\ell^{(0)} = 1/\ell$ and $h_\ell^{(t+1)} = \sum_{j=1}^{\ell} h_j^{(t)}$. Let
$\zeta(q) = \sum_{i \ge 1} i^{-q}$ for $q \ge 2$, and let $\bar\zeta(q_2)$ be $\log 2$ if
$q_2 = 1$ and $(1 - 2^{1-q_2}) \zeta(q_2)$ otherwise. Put
$f(\ell) = p_{\ell,k}^{\alpha} (H_\ell^{(q_1,r_1)})^m (h_\ell^{(s)})^n
(H_\ell^{(q_2,r_2,2)})^\beta$,
$E = m(r_1 - 1) + n(s - 1) + \beta(r_2 - 1)$, $A = \alpha + E + 1$,
$D = ((r_1 - 1)!)^m ((s - 1)!)^n ((r_2 - 1)!)^\beta$ and $Z = \zeta(q_1)^m \bar\zeta(q_2)^\beta$.
Then, as the natural number $x$ tends to infinity,
$$\sum_{\ell=1}^{x} f(\ell) \sim
\frac{((k-1)!)^\alpha Z x^A (\log x)^{\alpha+n}}{A D (\log\log x)^{\alpha(k-1)}}$$
and
$$\sum_{1 \le \ell \le x,\ p_{\ell,k} \le x} f(\ell) \sim
\frac{Z x^A (\log\log x)^{(E+1)(k-1)}}{A D ((k-1)!)^{E+1}
(\log x)^{m(r_1-1)+n(s-2)+\beta(r_2-1)+1}}.$$

The exponent of $\log x$ in the second formula is an integer, which is negative for some
parameters with $s = 1$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 15 (`jis-2024-24.4.1-thm-15`). -/
public theorem_wanted sum_squarefreeKPrime_pow_mul_hyperharmonic_products_isEquivalent
    {q₁ q₂ α β m k s n r₁ r₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : 1 ≤ n) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    let pk : ℕ → ℕ := fun l =>
      Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = k) (l - 1)
    let f : ℕ → ℝ := fun l =>
      (pk l : ℝ) ^ α * (signedIteratedPartialSum false (generalizedHarmonic q₁) r₁ l) ^ m *
        (hyperharmonic s l : ℝ) ^ n *
        (signedIteratedPartialSum false (alternatingGeneralizedHarmonic q₂) r₂ l) ^ β
    let E : ℕ := m * (r₁ - 1) + n * (s - 1) + β * (r₂ - 1)
    let Z : ℝ := (∑' i : ℕ, 1 / (i : ℝ) ^ q₁) ^ m * alternatingZeta q₂ ^ β
    let D : ℝ := ((r₁ - 1).factorial : ℝ) ^ m * ((s - 1).factorial : ℝ) ^ n *
      ((r₂ - 1).factorial : ℝ) ^ β
    ((fun x : ℕ => ∑ l ∈ Icc 1 x, f l) ~[atTop]
      fun x : ℕ => ((k - 1).factorial : ℝ) ^ α * Z * Real.log x ^ (α + n) *
        (x : ℝ) ^ (α + E + 1) /
          (D * ((α + E + 1 : ℕ) : ℝ) * Real.log (Real.log x) ^ (α * (k - 1)))) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x), f l) ~[atTop]
      fun x : ℕ => Z * (x : ℝ) ^ (α + E + 1) * Real.log (Real.log x) ^ ((E + 1) * (k - 1)) /
        (((α + E + 1 : ℕ) : ℝ) * D * ((k - 1).factorial : ℝ) ^ (E + 1) *
          Real.log x ^ ((m : ℤ) * ((r₁ : ℤ) - 1) + (n : ℤ) * ((s : ℤ) - 2) +
            (β : ℤ) * ((r₂ : ℤ) - 1) + 1)))


end

end MetaMathlibExt
