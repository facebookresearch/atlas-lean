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

This module re-exports results from Rusen Li, *Sums over Primes II*, including mixed products over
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
`sum_squarefreeKPrime_pow_mul_hyperharmonic_products_isEquivalent` is proved in
`MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree`.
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

end

end MetaMathlibExt
